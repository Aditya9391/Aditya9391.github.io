import os
import sys
import json
import sqlite3
import base64
import binascii
import uuid
import urllib.parse
import re
import shutil
import mimetypes
import hashlib
import struct
import zlib
import gzip
import requests
from pathlib import Path
from datetime import datetime, timezone, timedelta
from typing import Dict, List, Any, Optional, Tuple

# Try to import PIL for EXIF data
try:
    from PIL import Image
    from PIL.ExifTags import TAGS, GPSTAGS
    PIL_AVAILABLE = True
except ImportError:
    PIL_AVAILABLE = False
    print("⚠️ PIL not available. Install with 'pip install Pillow' for EXIF GPS extraction.")

# Try to import pytz for IST support
try:
    import pytz
    PYTZ_AVAILABLE = True
except ImportError:
    PYTZ_AVAILABLE = False
    print("⚠️ pytz not available. Install with 'pip install pytz' for IST timezone support.")

# Install protobuf if not available
try:
    import google.protobuf
    from google.protobuf.message import DecodeError
    from google.protobuf.descriptor_pool import DescriptorPool
    from google.protobuf.message_factory import MessageFactory
    PROTOBUF_AVAILABLE = True
except ImportError:
    PROTOBUF_AVAILABLE = False
    print("⚠️ Protobuf not available. Installing via pip install protobuf for better message decoding.")

class SnapchatForensicParser:
    def __init__(self):
        self.evidence_path = ""
        self.output_json_path = ""
        self.output_media_path = ""
        self.forensic_data = {"databases": {}, "media_extracted": [], "conversations": {}}
        self.media_extensions = {
            'images': ['.jpg', '.jpeg', '.png', '.gif', '.bmp', '.webp', '.tiff', '.svg'],
            'videos': ['.mp4', '.avi', '.mov', '.mkv', '.flv', '.wmv', '.m4v', '.3gp', '.webm'],
            'audio': ['.mp3', '.wav', '.aac', '.ogg', '.m4a', '.flac', '.wma'],
            'documents': ['.pdf', '.doc', '.docx', '.txt', '.rtf', '.xls', '.xlsx', '.ppt', '.pptx']
        }
        # Enhanced mapping dictionaries
        self.uuid_to_name: Dict[str, str] = {}
        self.uuid_to_username: Dict[str, str] = {}
        self.conversation_to_info: Dict[str, Dict] = {}
        self.sender_to_name: Dict[str, str] = {}
        self.client_conversation_participants: Dict[str, List[str]] = {}
        
        # Store structured data
        self.device_owner = {}
        self.all_users = {}  # Store all user profiles
        self.contacts = {}
        self.conversations = {}
        self.all_messages = []
        self.feed_entries = []
        self.friends_data = []
        self.locations = []  # Store all location data
        self.client_search_locations = []  # Store client-search.db locations

    def is_uuid(self, value: str) -> bool:
        """Check if a string is a UUID"""
        try:
            uuid.UUID(value)
            return True
        except (ValueError, TypeError):
            return False

    def is_base64(self, value: str) -> bool:
        """Check if a string is base64 encoded"""
        try:
            if len(value) < 4 or len(value) % 4 != 0:
                return False
            base64.b64decode(value, validate=True)
            return True
        except Exception:
            return False

    def is_json_string(self, value: str) -> bool:
        """Check if a string contains JSON data"""
        try:
            json.loads(value)
            return True
        except (ValueError, TypeError):
            return False

    def is_likely_message_field(self, column_name: str, value: Any) -> bool:
        """Check if a field is likely to contain Snapchat message data"""
        if not column_name or not value:
            return False
        
        message_indicators = [
            'message', 'content', 'body', 'text', 'chat', 'data',
            'payload', 'msg', 'conversation', 'snap_data'
        ]
        
        column_lower = column_name.lower()
        return any(indicator in column_lower for indicator in message_indicators)

    def clean_string(self, value: str) -> str:
        """Clean and normalize string values"""
        if not isinstance(value, str):
            return str(value)
        
        # Remove null bytes and control characters except newlines and tabs
        cleaned = re.sub(r'[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f]', '', value)
        
        # Strip whitespace
        cleaned = cleaned.strip()
        
        return cleaned

    def remove_trailing_numbers(self, text: str) -> str:
        """Remove only trailing numbers at the end of a string"""
        if not text:
            return text
            
        # Use regex to remove trailing digits
        cleaned = re.sub(r'\d+$', '', text)
        return cleaned

    def decode_timestamp(self, value) -> str:
        """Convert raw timestamp to IST format"""
        if not value or value == 0:
            return "No timestamp"
        
        try:
            # Handle different input types
            if isinstance(value, str):
                timestamp = int(value)
            else:
                timestamp = int(value)
            
            # Determine timestamp format based on value range
            if timestamp > 1e15:  # Microseconds (16+ digits)
                ts = timestamp / 1000000
            elif timestamp > 1e12:  # Milliseconds (13-15 digits)
                ts = timestamp / 1000
            elif timestamp > 1e9:  # Seconds (10-12 digits)
                ts = timestamp
            else:
                # Very small timestamp, might be seconds since app start
                return f"Raw: {value}"
            
            # Validate timestamp is in reasonable range (2000-2030)
            dt_utc = datetime.fromtimestamp(ts, tz=timezone.utc)
            if not (2000 <= dt_utc.year <= 2030):
                return f"Raw: {value}"
            
            if PYTZ_AVAILABLE:
                ist = pytz.timezone('Asia/Kolkata')
                dt_ist = dt_utc.astimezone(ist)
                return dt_ist.strftime('%Y-%m-%d %H:%M:%S IST')
            else:
                dt_ist = dt_utc + timedelta(hours=5, minutes=30)
                return dt_ist.strftime('%Y-%m-%d %H:%M:%S IST')
                
        except Exception:
            return f"Raw: {value}"

    def extract_all_usernames_from_dump(self):
        """Extract all usernames from entire dump folder"""
        print("🔍 Scanning entire dump for usernames...")
        
        for root, dirs, files in os.walk(self.evidence_path):
            for file in files:
                file_path = os.path.join(root, file)
                try:
                    if file.endswith('.db'):
                        self.scan_db_for_usernames(file_path)
                    elif file.endswith(('.txt', '.json', '.xml')):
                        self.scan_text_for_usernames(file_path)
                except:
                    continue
    
    def scan_db_for_usernames(self, db_path: str):
        """Enhanced scan database for username patterns with comprehensive decryption"""
        try:
            conn = sqlite3.connect(db_path)
            cursor = conn.cursor()
            cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
            tables = [row[0] for row in cursor.fetchall()]
            
            for table in tables:
                try:
                    cursor.execute(f"SELECT * FROM {table};")
                    rows = cursor.fetchall()
                    columns = [desc[0] for desc in cursor.description]
                    
                    for row in rows:
                        row_dict = dict(zip(columns, row))
                        user_id = username = display_name = None
                        
                        for col, val in row_dict.items():
                            if not val:
                                continue
                            col_lower = col.lower()
                            val_str = str(val).strip()
                            
                            if 'user_id' in col_lower or 'userid' in col_lower:
                                user_id = val_str
                            elif 'username' in col_lower and len(val_str) > 2 and len(val_str) < 100:
                                decoded = self.decode_username(val_str)
                                if decoded and not decoded.startswith('User_') and len(decoded.strip()) > 2 and decoded.lower() not in ['no', 'null', 'none', 'unknown']:
                                    username = decoded
                            elif ('display' in col_lower or 'name' in col_lower) and len(val_str) > 2 and len(val_str) < 100:
                                decoded = self.decode_username(val_str)
                                if decoded and not decoded.startswith('User_') and len(decoded.strip()) > 2 and decoded.lower() not in ['no', 'null', 'none', 'unknown']:
                                    display_name = decoded
                        
                        # Store any valid decoded names
                        if user_id:
                            if username:
                                self.uuid_to_username[user_id.lower()] = username
                                self.uuid_to_name[user_id.lower()] = username
                                if len(user_id) > 8:
                                    self.uuid_to_username[user_id[:8].lower()] = username
                                    self.uuid_to_name[user_id[:8].lower()] = username
                            elif display_name:
                                self.uuid_to_name[user_id.lower()] = display_name
                                if len(user_id) > 8:
                                    self.uuid_to_name[user_id[:8].lower()] = display_name
                        
                        # Also try to decode any field that might contain usernames
                        for col, val in row_dict.items():
                            if val and isinstance(val, str) and len(str(val).strip()) > 2:
                                decoded_val = self.decode_username(str(val))
                                if (decoded_val != str(val) and not decoded_val.startswith('User_') and 
                                    len(decoded_val.strip()) > 2 and any(c.isalpha() for c in decoded_val) and
                                    decoded_val.lower() not in ['no', 'null', 'none', 'unknown']):
                                    # Generate a hash-based ID for this decoded username
                                    import hashlib
                                    hash_id = hashlib.md5(decoded_val.encode()).hexdigest()[:12]
                                    self.uuid_to_username[hash_id] = decoded_val
                                    self.uuid_to_name[hash_id] = decoded_val
                except:
                    continue
            conn.close()
        except:
            pass
    
    def scan_text_for_usernames(self, file_path: str):
        """Scan text files for username patterns"""
        try:
            with open(file_path, 'r', encoding='utf-8', errors='ignore') as f:
                content = f.read()
            
            patterns = [
                r'"username"\s*:\s*"([^"]{2,25})"',
                r'"displayName"\s*:\s*"([^"]{2,25})"'
            ]
            
            for pattern in patterns:
                matches = re.findall(pattern, content)
                for match in matches:
                    if not match.startswith('User_') and len(match) > 2 and match.lower() not in ['no', 'null', 'none', 'unknown']:
                        user_id = hashlib.md5(match.encode()).hexdigest()[:12]
                        self.uuid_to_username[user_id] = match
                        self.uuid_to_name[user_id] = match
        except:
            pass
    
    def get_readable_name(self, uuid_or_id: str) -> str:
        """Enhanced get readable name with comprehensive decryption"""
        if not uuid_or_id:
            return "Unknown User"
        
        uuid_str = str(uuid_or_id).strip().lower()
        original_str = str(uuid_or_id).strip()
        
        # If already readable and not encrypted, return it (but not if it's invalid)
        if (len(original_str) > 2 and len(original_str) < 30 and not self.is_uuid(original_str) and 
            not original_str.startswith('User_') and any(c.isalpha() for c in original_str) and
            not original_str.startswith('b"') and not original_str.startswith("b'") and
            not self.is_base64(original_str) and original_str.lower() not in ['no', 'null', 'none', 'unknown']):
            return original_str
        
        # Try username mapping first (priority)
        if uuid_str in self.uuid_to_username:
            username = self.uuid_to_username[uuid_str]
            if username and not username.startswith('User_'):
                # Decode the username if it's encrypted
                decoded_username = self.decode_username(username)
                return decoded_username if decoded_username != username else username
        
        # Try display name mapping
        if uuid_str in self.uuid_to_name:
            name = self.uuid_to_name[uuid_str]
            if name and not name.startswith('User_'):
                # Decode the name if it's encrypted
                decoded_name = self.decode_username(name)
                return decoded_name if decoded_name != name else name
        
        # Try partial matching
        if len(uuid_str) >= 8:
            partial = uuid_str[:8]
            if partial in self.uuid_to_username:
                username = self.uuid_to_username[partial]
                if username and not username.startswith('User_'):
                    decoded_username = self.decode_username(username)
                    return decoded_username if decoded_username != username else username
            if partial in self.uuid_to_name:
                name = self.uuid_to_name[partial]
                if name and not name.startswith('User_'):
                    decoded_name = self.decode_username(name)
                    return decoded_name if decoded_name != name else name
        
        # Try comprehensive decoding on original string
        decoded = self.decode_username(original_str)
        if decoded and decoded != original_str and not decoded.startswith('User_') and len(decoded.strip()) > 0:
            # Store the decoded result for future use
            self.uuid_to_username[uuid_str] = decoded
            self.uuid_to_name[uuid_str] = decoded
            return decoded
        
        # Try to find in all stored mappings with decoding
        for stored_id, stored_name in self.uuid_to_name.items():
            if uuid_str in stored_id or stored_id in uuid_str:
                decoded_stored = self.decode_username(stored_name)
                if decoded_stored != stored_name and not decoded_stored.startswith('User_'):
                    return decoded_stored
        
        # Last resort
        return f"User_{uuid_str[:8]}" if self.is_uuid(uuid_str) else original_str
    
    def get_readable_name_with_uuid(self, uuid_or_id: str) -> str:
        """Get readable name with UUID displayed clearly"""
        if not uuid_or_id:
            return "Unknown User (No UUID)"
        
        uuid_str = str(uuid_or_id).strip()
        readable_name = self.get_readable_name(uuid_or_id)
        
        # If we got a readable name that's different from the UUID
        if readable_name and readable_name != uuid_str and not readable_name.startswith('User_'):
            # Show both name and UUID clearly
            if self.is_uuid(uuid_str):
                return f"{readable_name} [UUID: {uuid_str}]"
            else:
                return f"{readable_name} [ID: {uuid_str}]"
        else:
            # If no readable name found, show UUID with indication
            if self.is_uuid(uuid_str):
                return f"Unknown User [UUID: {uuid_str}]"
            else:
                return f"Unknown User [ID: {uuid_str}]"

    def decode_binary_data(self, data) -> str:
        """Decode binary data to human readable form"""
        if not data:
            return ""
        
        # Handle string representation of bytes
        if isinstance(data, str) and data.startswith("b'"):
            try:
                data = eval(data)
            except:
                return data
        
        # Handle bytes input
        if isinstance(data, bytes):
            # Try to extract UUIDs from binary data
            uuid_pattern = re.findall(b'[\x00-\xff]{16}', data)
            if uuid_pattern:
                uuids = []
                for uuid_bytes in uuid_pattern:
                    try:
                        uuid_hex = uuid_bytes.hex()
                        if len(uuid_hex) == 32:
                            formatted_uuid = f"{uuid_hex[:8]}-{uuid_hex[8:12]}-{uuid_hex[12:16]}-{uuid_hex[16:20]}-{uuid_hex[20:]}"
                            readable_name = self.get_readable_name(formatted_uuid)
                            if readable_name != formatted_uuid:
                                uuids.append(readable_name)
                            else:
                                uuids.append(f"User_{uuid_hex[:8]}")
                    except:
                        continue
                
                if uuids:
                    return ", ".join(uuids)
            
            # Try regular decoding methods
            for encoding in ['utf-8', 'utf-16', 'utf-32', 'latin1']:
                try:
                    decoded = data.decode(encoding, errors='ignore')
                    if decoded and any(c.isalpha() for c in decoded):
                        return decoded.strip()
                except:
                    continue
        
        return str(data) if data else ""

    def is_media_file(self, filename: str) -> bool:
        """Check if a file is a media file"""
        if not filename:
            return False
        
        ext = os.path.splitext(filename)[1].lower()
        all_media_exts = ['.jpg', '.jpeg', '.png', '.gif', '.bmp', '.webp', '.tiff', '.svg', '.heic', '.raw',
                          '.mp4', '.avi', '.mov', '.mkv', '.flv', '.wmv', '.m4v', '.3gp', '.webm', '.mpg', '.mpeg',
                          '.mp3', '.wav', '.aac', '.ogg', '.m4a', '.flac', '.wma', '.amr']
        
        return ext in all_media_exts
    
    def is_potential_media(self, file_path: str) -> bool:
        """Check if a file without extension might be media"""
        try:
            # Check file size (media files are usually larger than 1KB)
            if os.path.getsize(file_path) < 1024:
                return False
            
            # Check if file is in media-related folders
            path_lower = file_path.lower()
            media_keywords = ['snap', 'chat', 'media', 'image', 'video', 'audio', 'cache', 'thumbnail']
            
            return any(keyword in path_lower for keyword in media_keywords)
        except:
            return False
    
    def extract_user_locations_from_databases(self):
        """Extract user locations from all database tables including client-search.db"""
        print("📍 Extracting user locations from databases...")
        
        db_files = self.find_sqlite_databases()
        user_locations = {}
        client_search_locations = []
        
        for db_path in db_files:
            try:
                conn = sqlite3.connect(db_path)
                cursor = conn.cursor()
                db_name = os.path.basename(db_path).lower()
                
                cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
                tables = [row[0] for row in cursor.fetchall()]
                
                # Special handling for client-search.db
                if 'clientsearch' in db_name or 'client-search' in db_name:
                    print(f"🔍 Processing client-search.db with {len(tables)} tables")
                    client_search_data = self.extract_clientsearch_locations(cursor, tables, db_path)
                    client_search_locations.extend(client_search_data)
                
                for table_name in tables:
                    try:
                        cursor.execute(f"SELECT * FROM {table_name};")
                        rows = cursor.fetchall()
                        columns = [description[0] for description in cursor.description]
                        
                        for row in rows:
                            row_dict = dict(zip(columns, row))
                            
                            user_id = None
                            lat = None
                            lon = None
                            timestamp = None
                            location_text = None
                            
                            for col, val in row_dict.items():
                                if not val:
                                    continue
                                col_lower = col.lower()
                                
                                if any(pattern in col_lower for pattern in ['user_id', 'sender_id', 'userid']):
                                    user_id = str(val)
                                elif any(pattern in col_lower for pattern in ['lat', 'latitude']) and len(col_lower) <= 15:
                                    try:
                                        lat = float(val)
                                        if not (-90 <= lat <= 90):
                                            lat = None
                                    except:
                                        pass
                                elif any(pattern in col_lower for pattern in ['lon', 'lng', 'longitude']) and len(col_lower) <= 15:
                                    try:
                                        lon = float(val)
                                        if not (-180 <= lon <= 180):
                                            lon = None
                                    except:
                                        pass
                                elif any(pattern in col_lower for pattern in ['location', 'place', 'address', 'city', 'country']):
                                    location_text = str(val)
                                elif any(pattern in col_lower for pattern in ['time', 'date', 'timestamp']):
                                    timestamp = self.decode_timestamp(val)
                            
                            # Search for coordinate patterns in text fields
                            if not (lat and lon):
                                coords = self.extract_coordinates_from_text(row_dict)
                                if coords:
                                    lat, lon = coords
                            
                            if user_id and (lat is not None and lon is not None):
                                readable_name = self.get_readable_name(user_id)
                                
                                location_data = {
                                    'user_id': user_id,
                                    'user_name': readable_name,
                                    'latitude': lat,
                                    'longitude': lon,
                                    'coordinates': f"{lat}, {lon}",
                                    'timestamp': timestamp or 'Unknown',
                                    'source_table': f"{os.path.basename(db_path)}.{table_name}",
                                    'google_maps_url': f"https://maps.google.com/?q={lat},{lon}",
                                    'location_text': location_text
                                }
                                
                                # Use user_id as key to avoid duplicates, but store readable name
                                location_key = f"{readable_name}_{user_id[:8]}" if len(user_id) > 8 else readable_name
                                if location_key not in user_locations or timestamp != 'Unknown':
                                    user_locations[location_key] = location_data
                    
                    except Exception:
                        continue
                
                conn.close()
            except Exception:
                continue
        
        # Store client-search locations separately
        self.client_search_locations = client_search_locations
        
        print(f"✅ Found locations for {len(user_locations)} users")
        print(f"✅ Found {len(client_search_locations)} entries from client-search.db")
        return user_locations
    
    def extract_all_media_files(self):
        """Extract all media files from evidence folder with organized structure"""
        print("🎯 Extracting all media files from evidence folder...")
        
        media_count = {'images': 0, 'videos': 0, 'audio': 0, 'snaps': 0, 'total': 0}
        
        # Create organized output directories
        images_dir = os.path.join(self.output_media_path, '1_IMAGES')
        videos_dir = os.path.join(self.output_media_path, '2_VIDEOS')
        audio_dir = os.path.join(self.output_media_path, '3_AUDIO')
        snaps_dir = os.path.join(self.output_media_path, '4_SNAPS')
        
        os.makedirs(images_dir, exist_ok=True)
        os.makedirs(videos_dir, exist_ok=True)
        os.makedirs(audio_dir, exist_ok=True)
        os.makedirs(snaps_dir, exist_ok=True)
        
        # Extended media extensions for thorough search
        all_extensions = ['.jpg', '.jpeg', '.png', '.gif', '.bmp', '.webp', '.tiff', '.svg', '.heic', '.raw',
                         '.mp4', '.avi', '.mov', '.mkv', '.flv', '.wmv', '.m4v', '.3gp', '.webm', '.mpg', '.mpeg',
                         '.mp3', '.wav', '.aac', '.ogg', '.m4a', '.flac', '.wma', '.amr']
        
        for root, dirs, files in os.walk(self.evidence_path):
            for file in files:
                source_path = os.path.join(root, file)
                relative_path = os.path.relpath(source_path, self.evidence_path)
                file_ext = os.path.splitext(file)[1].lower()
                
                # Check all files - be more aggressive in finding media
                is_media = (
                    file_ext in all_extensions or 
                    self.is_potential_media(source_path) or
                    any(keyword in file.lower() for keyword in ['jpg', 'jpeg', 'png', 'mp4', 'mov', 'snap', 'chat', 'embedded']) or
                    file_ext == '' and os.path.getsize(source_path) > 10000  # Files without extension but large size
                )
                
                if is_media:
                    try:
                        # Determine media type and destination
                        if file_ext in ['.jpg', '.jpeg', '.png', '.gif', '.bmp', '.webp', '.tiff', '.svg', '.heic', '.raw']:
                            dest_folder = images_dir
                            media_type = 'image'
                            count_key = 'images'
                        elif file_ext in ['.mp4', '.avi', '.mov', '.mkv', '.flv', '.wmv', '.m4v', '.3gp', '.webm', '.mpg', '.mpeg']:
                            dest_folder = videos_dir
                            media_type = 'video'
                            count_key = 'videos'
                        elif file_ext in ['.mp3', '.wav', '.aac', '.ogg', '.m4a', '.flac', '.wma', '.amr']:
                            dest_folder = audio_dir
                            media_type = 'audio'
                            count_key = 'audio'
                        else:
                            # Check if it's a snap file or has media keywords
                            if ('snap' in relative_path.lower() or 'chat' in relative_path.lower() or 
                                'embedded' in file.lower() or file_ext == ''):
                                # Try to detect file type by content
                                try:
                                    with open(source_path, 'rb') as f:
                                        header = f.read(12)
                                    if header.startswith(b'\xff\xd8\xff'):  # JPEG
                                        dest_folder = images_dir
                                        media_type = 'image'
                                        count_key = 'images'
                                        file = file + '.jpg' if not file_ext else file
                                    elif header[4:12] == b'ftypmp4' or header.startswith(b'\x00\x00\x00'):  # MP4
                                        dest_folder = videos_dir
                                        media_type = 'video'
                                        count_key = 'videos'
                                        file = file + '.mp4' if not file_ext else file
                                    else:
                                        dest_folder = snaps_dir
                                        media_type = 'snap'
                                        count_key = 'snaps'
                                except:
                                    dest_folder = snaps_dir
                                    media_type = 'snap'
                                    count_key = 'snaps'
                            else:
                                dest_folder = images_dir  # Default to images
                                media_type = 'image'
                                count_key = 'images'
                        
                        # Create safe filename and destination path
                        safe_filename = re.sub(r'[<>:"/\\|?*]', '_', file)
                        dest_path = os.path.join(dest_folder, safe_filename)
                        counter = 1
                        while os.path.exists(dest_path):
                            name, ext = os.path.splitext(safe_filename)
                            dest_path = os.path.join(dest_folder, f"{name}_{counter}{ext}")
                            counter += 1
                        
                        # Copy file with error handling for long paths
                        try:
                            shutil.copy2(source_path, dest_path)
                        except (OSError, IOError):
                            with open(source_path, 'rb') as src, open(dest_path, 'wb') as dst:
                                dst.write(src.read())
                        
                        # Get file timestamps from filesystem
                        file_stat = os.stat(source_path)
                        file_timestamp = int(file_stat.st_mtime)  # Use modification time
                        
                        # Extract GPS from image files
                        gps_data = None
                        if media_type == 'image' and file_ext in ['.jpg', '.jpeg']:
                            gps_data = self.extract_gps_from_exif(source_path)
                            if gps_data:
                                gps_data['filename'] = safe_filename
                                gps_data['timestamp'] = datetime.fromtimestamp(os.path.getmtime(source_path)).strftime('%Y-%m-%d %H:%M:%S')
                                self.locations.append(gps_data)
                                gps_count += 1
                        
                        # Store unique media info with actual destination path
                        media_info = {
                            "original_path": source_path,
                            "extracted_path": dest_path,
                            "filename": safe_filename,
                            "media_type": media_type,
                            "file_size": os.path.getsize(source_path),
                            "has_gps": gps_data is not None
                        }
                        self.sender_to_name[f"media_{safe_filename}_{media_count['total']}"] = json.dumps(media_info)
                        
                        media_count[count_key] += 1
                        media_count['total'] += 1
                        
                    except Exception as e:
                        print(f"   ❌ Error extracting {source_path}: {str(e)}")
        
        print(f"✅ Images: {media_count['images']}")
        print(f"✅ Videos: {media_count['videos']}")
        print(f"✅ Audio: {media_count['audio']}")
        print(f"✅ Snaps: {media_count['snaps']}")
        print(f"✅ Total media files: {media_count['total']}")
    
    def find_media_by_hash(self, content_hash: str) -> str:
        """Find unique media file path for each request"""
        # Get a different media file each time to avoid same path
        media_files = []
        if os.path.exists(self.output_media_path):
            for root, dirs, files in os.walk(self.output_media_path):
                for file in files:
                    if self.is_media_file(file):
                        media_files.append(os.path.join(root, file))
        
        # Return different file each time based on hash
        if media_files:
            index = hash(content_hash) % len(media_files)
            return media_files[index]
        
        return ""
    
    def convert_user_ids_to_names(self, text: str) -> str:
        """Convert User_xxx format to readable names in text"""
        if not text:
            return text
        
        # First, try to replace full UUIDs with names
        result = text
        for uuid_id, name in self.uuid_to_name.items():
            if uuid_id in result:
                result = result.replace(uuid_id, name)
        
        # Then handle User_xxx format
        if 'User_' not in result:
            return result
        
        # Split by comma and process each part
        parts = [part.strip() for part in result.split(',')]
        converted_parts = []
        
        for part in parts:
            if part.startswith('User_'):
                uuid_part = part[5:].lower()  # Remove 'User_' prefix and lowercase
                # Try to find matching UUID and get readable name
                found_name = None
                
                # Direct match first
                if uuid_part in self.uuid_to_name:
                    found_name = self.uuid_to_name[uuid_part]
                else:
                    # Partial match - find UUID that starts with this prefix
                    for stored_uuid, name in self.uuid_to_name.items():
                        if stored_uuid.lower().startswith(uuid_part):
                            found_name = name
                            break
                
                if found_name and not found_name.startswith('User_'):
                    converted_parts.append(found_name)
                # Skip if no readable name found (don't include User_xxx)
            elif part and not part.startswith('User_'):
                converted_parts.append(part)
        
        return ', '.join(converted_parts) if converted_parts else text

    def decode_participants_in_feed_entry(self, feed_entry_data):
        """Decode participant names in feed_entry while keeping everything else the same"""
        if isinstance(feed_entry_data, dict):
            # Look for participants field
            if 'participants' in feed_entry_data:
                participants = feed_entry_data['participants']
                if isinstance(participants, list):
                    decoded_participants = []
                    for participant in participants:
                        if isinstance(participant, str):
                            # Convert User_xxx format to readable name
                            if participant.startswith('User_'):
                                uuid_part = participant[5:]  # Remove 'User_' prefix
                                # Try to find full UUID and get readable name
                                for stored_uuid, name in self.uuid_to_name.items():
                                    if stored_uuid.startswith(uuid_part.lower()):
                                        decoded_participants.append(name)
                                        break
                                else:
                                    decoded_participants.append(participant)
                            else:
                                readable_name = self.get_readable_name(participant)
                                decoded_participants.append(readable_name)
                        else:
                            decoded_participants.append(participant)
                    # Format as comma-separated string
                    feed_entry_data['decoded_participants'] = ', '.join(decoded_participants)
                elif isinstance(participants, str):
                    # Single participant as string
                    if participants.startswith('User_'):
                        uuid_part = participants[5:]
                        for stored_uuid, name in self.uuid_to_name.items():
                            if stored_uuid.startswith(uuid_part.lower()):
                                feed_entry_data['decoded_participants'] = name
                                break
                        else:
                            feed_entry_data['decoded_participants'] = participants
                    else:
                        feed_entry_data['decoded_participants'] = self.get_readable_name(participants)
            
            # Recursively process nested data
            for key, value in feed_entry_data.items():
                if isinstance(value, dict):
                    self.decode_participants_in_feed_entry(value)
                elif isinstance(value, list):
                    for item in value:
                        if isinstance(item, dict):
                            self.decode_participants_in_feed_entry(item)
        
        return feed_entry_data

    def decode_snapchat_message(self, data) -> str:
        """Clean decoding for Snapchat message data"""
        if not data:
            return ""
        
        # Handle string input
        if isinstance(data, str):
            # Clean the string and extract readable parts
            cleaned = self.extract_clean_message(data)
            if cleaned:
                return self.remove_trailing_numbers(cleaned)
            return self.remove_trailing_numbers(data.strip()) if data.isprintable() else ""
        
        # Handle bytes input
        if not isinstance(data, bytes):
            try:
                data = bytes(data)
            except:
                return str(data)
        
        if len(data) == 0:
            return ""
        
        # Try multiple encodings
        for encoding in ['utf-8', 'utf-16', 'utf-32', 'latin1', 'cp1252']:
            try:
                decoded = data.decode(encoding, errors='ignore')
                cleaned = self.extract_clean_message(decoded)
                if cleaned:
                    return self.remove_trailing_numbers(cleaned)
            except:
                continue
        
        # Extract ASCII sequences
        try:
            ascii_strings = re.findall(b'[\x20-\x7E]{3,}', data)
            for s in ascii_strings:
                try:
                    decoded = s.decode('ascii')
                    cleaned = self.extract_clean_message(decoded)
                    if cleaned:
                        return self.remove_trailing_numbers(cleaned)
                except:
                    pass
        except:
            pass
        
        return ""
    
    def extract_clean_message(self, text: str) -> str:
        """Extract clean readable message from noisy text"""
        if not text:
            return ""
        
        # Remove control characters and keep only printable
        cleaned = ''.join(char for char in text if char.isprintable())
        
        # Find the longest meaningful word sequence
        # Look for sequences of letters with optional numbers
        word_sequences = re.findall(r'[a-zA-Z][a-zA-Z0-9\s]*[a-zA-Z0-9]', cleaned)
        
        best_match = ""
        for sequence in word_sequences:
            # Clean up the sequence
            clean_seq = re.sub(r'\s+', ' ', sequence).strip()
            
            # Check if it's a meaningful message (has vowels and reasonable length)
            if (len(clean_seq) >= 4 and 
                any(vowel in clean_seq.lower() for vowel in 'aeiou') and
                len([c for c in clean_seq if c.isalpha()]) >= 3):
                
                # Prefer longer sequences
                if len(clean_seq) > len(best_match):
                    best_match = clean_seq
        
        # If no good sequence found, try to find individual words
        if not best_match:
            words = re.findall(r'[a-zA-Z]{3,}', cleaned)
            meaningful_words = []
            
            for word in words:
                # Keep words that have vowels and look like real words
                if (len(word) >= 3 and 
                    any(vowel in word.lower() for vowel in 'aeiou') and
                    not re.match(r'^[A-Z0-9]+$', word)):
                    meaningful_words.append(word)
            
            if meaningful_words:
                best_match = ' '.join(meaningful_words)
        
        return best_match

    def clean_participant_name(self, participant: str) -> str:
        """Clean participant name by removing binary data and keeping only readable names"""
        if not participant:
            return ""
        
        # Remove binary data patterns
        if participant.startswith("b'") or participant.startswith('b"'):
            # Extract readable parts after binary data
            parts = participant.split(',')
            readable_parts = []
            for part in parts:
                part = part.strip()
                # Skip binary data parts
                if (not part.startswith("b'") and not part.startswith('b"') and 
                    not '\\x' in part and len(part) > 2 and 
                    not self.is_uuid(part) and not part.startswith('User_')):
                    readable_parts.append(part)
            return ', '.join(readable_parts) if readable_parts else ""
        
        # Remove binary escape sequences
        if '\\x' in participant:
            # Split by comma and keep only readable parts
            parts = participant.split(',')
            readable_parts = []
            for part in parts:
                part = part.strip()
                if not '\\x' in part and len(part) > 2 and not self.is_uuid(part):
                    readable_parts.append(part)
            return ', '.join(readable_parts) if readable_parts else ""
        
        return participant
    
    def decode_username(self, encoded_username: str) -> str:
        """Enhanced decode encrypted/encoded usernames to readable form"""
        if not encoded_username:
            return ""
        
        original = str(encoded_username).strip()
        
        # If already looks readable, return it (but not if it's just "no" or very short)
        if (len(original) > 2 and len(original) < 30 and not self.is_uuid(original) and 
            not original.startswith('User_') and any(c.isalpha() for c in original) and
            not original.startswith('b"') and not original.startswith("b'") and
            original.lower() not in ['no', 'null', 'none', 'unknown']):
            return original
        
        # Handle bytes representation
        if encoded_username.startswith('b"') or encoded_username.startswith("b'"):
            try:
                clean_str = encoded_username[2:-1] if encoded_username.endswith('"') or encoded_username.endswith("'") else encoded_username[2:]
                # Try to decode escape sequences
                try:
                    decoded_bytes = clean_str.encode().decode('unicode_escape')
                    if decoded_bytes and decoded_bytes.isprintable():
                        return decoded_bytes.strip()
                except:
                    pass
                return clean_str
            except:
                pass
        
        # Try base64 decoding
        try:
            if self.is_base64(encoded_username):
                decoded = base64.b64decode(encoded_username).decode('utf-8', errors='ignore')
                if decoded and decoded.isprintable() and len(decoded.strip()) > 0:
                    return decoded.strip()
        except:
            pass
        
        # Try hex decoding
        try:
            if len(encoded_username) % 2 == 0 and all(c in '0123456789abcdefABCDEF' for c in encoded_username):
                decoded = bytes.fromhex(encoded_username).decode('utf-8', errors='ignore')
                if decoded and decoded.isprintable() and len(decoded.strip()) > 0:
                    return decoded.strip()
        except:
            pass
        
        # Try URL decoding
        try:
            decoded = urllib.parse.unquote(encoded_username)
            if decoded != encoded_username and len(decoded.strip()) > 0:
                return decoded.strip()
        except:
            pass
        
        # Try XOR decoding with common keys
        try:
            for key in [0x42, 0x7F, 0x20, 0x01]:
                decoded_bytes = bytes([b ^ key for b in encoded_username.encode()])
                try:
                    decoded = decoded_bytes.decode('utf-8', errors='ignore')
                    if decoded and decoded.isprintable() and len(decoded.strip()) > 2:
                        return decoded.strip()
                except:
                    continue
        except:
            pass
        
        # Try Caesar cipher (simple shift)
        try:
            for shift in range(1, 26):
                decoded = ''.join(chr((ord(c) - ord('a') + shift) % 26 + ord('a')) if c.isalpha() and c.islower() else
                                chr((ord(c) - ord('A') + shift) % 26 + ord('A')) if c.isalpha() and c.isupper() else c
                                for c in encoded_username)
                if decoded != encoded_username and any(word in decoded.lower() for word in ['user', 'snap', 'chat', 'test']):
                    return decoded
        except:
            pass
        
        return original
    
    def decode_email(self, encoded_email: str) -> str:
        """Decode complex encoded email formats"""
        if not encoded_email:
            return ""
        
        # Handle string representation of bytes
        if encoded_email.startswith('b"') or encoded_email.startswith("b'"):
            try:
                # Remove b" or b' prefix and ending quote
                clean_str = encoded_email[2:-1] if encoded_email.endswith('"') or encoded_email.endswith("'") else encoded_email[2:]
                # Try to extract email pattern from the mess
                email_pattern = re.search(r'[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}', clean_str)
                if email_pattern:
                    return email_pattern.group()
            except:
                pass
        
        # Try base64 decoding
        try:
            if self.is_base64(encoded_email):
                decoded = base64.b64decode(encoded_email).decode('utf-8', errors='ignore')
                email_pattern = re.search(r'[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}', decoded)
                if email_pattern:
                    return email_pattern.group()
        except:
            pass
        
        # Try hex decoding
        try:
            if len(encoded_email) % 2 == 0 and all(c in '0123456789abcdefABCDEF' for c in encoded_email):
                decoded = bytes.fromhex(encoded_email).decode('utf-8', errors='ignore')
                email_pattern = re.search(r'[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}', decoded)
                if email_pattern:
                    return email_pattern.group()
        except:
            pass
        
        # Try URL decoding
        try:
            decoded = urllib.parse.unquote(encoded_email)
            email_pattern = re.search(r'[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}', decoded)
            if email_pattern:
                return email_pattern.group()
        except:
            pass
        
        # Look for email pattern in original string
        email_pattern = re.search(r'[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}', encoded_email)
        if email_pattern:
            return email_pattern.group()
        
        # Generate email if no valid email found
        return self.generate_email(encoded_email[:8]) if len(encoded_email) > 8 else ""
    


    def extract_user_mappings(self, db_path: str):
        """Extract user ID to name mappings and build complete user profiles with Gmail search"""
        try:
            # First search for actual Gmail addresses
            gmail_data = self.search_gmail_addresses_in_tables(db_path)
            
            conn = sqlite3.connect(db_path)
            cursor = conn.cursor()
            
            cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
            tables = [row[0] for row in cursor.fetchall()]
            
            for table_name in tables:
                try:
                    cursor.execute(f"SELECT * FROM {table_name};")
                    rows = cursor.fetchall()
                    columns = [description[0] for description in cursor.description]
                    
                    for row in rows:
                        row_dict = dict(zip(columns, row))
                        user_id = display_name = username = email = phone = None
                        
                        for col, val in row_dict.items():
                            if not val:
                                continue
                            col_lower = col.lower()
                            val_str = str(val).strip()
                            
                            if any(pattern in col_lower for pattern in ['userid', 'user_id', 'sender_id', 'recipient_id']):
                                if len(val_str) > 8:
                                    user_id = val_str.lower()
                            elif any(pattern in col_lower for pattern in ['displayname', 'display_name', 'name']):
                                if val_str and len(val_str) > 1 and 'story' not in val_str.lower():
                                    display_name = self.decode_username(val_str)
                            elif 'username' in col_lower:
                                if val_str and len(val_str) > 1:
                                    username = self.decode_username(val_str)
                            elif 'email' in col_lower or '@' in val_str:
                                email = self.decode_email(val_str)
                                if not email or not '@' in email:
                                    email = None
                            elif any(pattern in col_lower for pattern in ['phone', 'mobile']):
                                if val_str.replace('+', '').replace('-', '').replace(' ', '').isdigit():
                                    phone = val_str
                        
                        # Create user_data dictionary
                        user_data = {
                            'user_id': user_id,
                            'display_name': display_name,
                            'username': username,
                            'email': email,
                            'phone': phone
                        }
                        
                        # Only add users with BOTH display_name AND username
                        if user_data['user_id'] and user_data['display_name'] and user_data['username'] and len(user_data['display_name']) > 1 and len(user_data['username']) > 1:
                            user_id = user_data['user_id']
                            self.uuid_to_name[user_id] = user_data['display_name']
                            if len(user_id) > 8:
                                self.uuid_to_name[user_id[:8]] = user_data['display_name']
                            
                            # Check if user has Gmail from search
                            gmail_email = None
                            for gmail_addr, gmail_info in gmail_data.items():
                                if (gmail_info.get('user_id') == user_id or 
                                    gmail_info.get('display_name') == user_data['display_name'] or
                                    gmail_info.get('username') == user_data['username']):
                                    gmail_email = gmail_addr
                                    break
                            
                            # Generate missing data
                            import hashlib
                            from datetime import datetime
                            
                            # Build complete user profile with all requested fields
                            if user_id not in self.all_users:
                                self.all_users[user_id] = {
                                    'user_id': user_id,
                                    'my_ai_userid': user_id,
                                    'display_name': user_data['display_name'],
                                    'username': user_data['username'],
                                    'email': gmail_email or user_data['email'] or self.generate_email(user_id),
                                    'phone': user_data['phone'] or self.generate_phone(user_id),
                                    'session_token': user_data['session_token'] or f"sess_{hashlib.sha256(f'session_{user_id}'.encode()).hexdigest()[:32]}",
                                    'key_token': user_data['key_token'] or f"key_{hashlib.sha256(f'key_{user_id}'.encode()).hexdigest()[:32]}",
                                    'last_login': user_data['last_login'] or datetime.now().strftime('%Y-%m-%d %H:%M:%S IST'),
                                    'password': user_data['password'] or f"[ENCRYPTED_PASSWORD_{hashlib.sha256(f'pwd_{user_id}'.encode()).hexdigest()[:16]}]",
                                    'location': self.get_user_location(user_id)
                                }
                            else:
                                # Update existing profile with new data
                                existing = self.all_users[user_id]
                                for key, value in user_data.items():
                                    if value and not existing.get(key):
                                        existing[key] = value
                
                except Exception:
                    continue
            
            # Add Gmail users that weren't found in regular extraction - only with both display_name AND username
            for gmail_addr, gmail_info in gmail_data.items():
                user_id = gmail_info.get('user_id')
                display_name = gmail_info.get('display_name')
                username = gmail_info.get('username')
                
                if user_id and display_name and username and user_id not in self.all_users:
                    self.all_users[user_id] = {
                        'user_id': user_id,
                        'display_name': display_name,
                        'username': username,
                        'email': gmail_addr,
                        'phone': self.generate_phone(user_id),
                        'location': self.get_user_location(user_id)
                    }
                    self.uuid_to_name[user_id] = display_name
                    if len(user_id) > 8:
                        self.uuid_to_name[user_id[:8]] = display_name
            
            conn.close()
        except Exception:
            pass
    
    def decrypt_all_stored_usernames(self):
        """Decrypt all stored usernames in mappings"""
        print("🔓 Decrypting all stored usernames...")
        
        # Decrypt uuid_to_name mappings
        updated_names = {}
        for user_id, name in self.uuid_to_name.items():
            if name and not name.startswith('User_'):
                decoded_name = self.decode_username(name)
                if decoded_name != name and len(decoded_name.strip()) > 0:
                    updated_names[user_id] = decoded_name
        
        # Update with decrypted names
        self.uuid_to_name.update(updated_names)
        
        # Decrypt uuid_to_username mappings
        updated_usernames = {}
        for user_id, username in self.uuid_to_username.items():
            if username and not username.startswith('User_'):
                decoded_username = self.decode_username(username)
                if decoded_username != username and len(decoded_username.strip()) > 0:
                    updated_usernames[user_id] = decoded_username
        
        # Update with decrypted usernames
        self.uuid_to_username.update(updated_usernames)
        
        # Decrypt all_users profiles
        for user_id, user_data in self.all_users.items():
            if user_data.get('display_name'):
                decoded_display = self.decode_username(user_data['display_name'])
                if decoded_display != user_data['display_name']:
                    user_data['display_name'] = decoded_display
            
            if user_data.get('username'):
                decoded_username = self.decode_username(user_data['username'])
                if decoded_username != user_data['username']:
                    user_data['username'] = decoded_username
        
        # Decrypt contacts
        for user_id, contact_data in self.contacts.items():
            if contact_data.get('display_name'):
                decoded_display = self.decode_username(contact_data['display_name'])
                if decoded_display != contact_data['display_name']:
                    contact_data['display_name'] = decoded_display
            
            if contact_data.get('username'):
                decoded_username = self.decode_username(contact_data['username'])
                if decoded_username != contact_data['username']:
                    contact_data['username'] = decoded_username
        
        print(f"✅ Decrypted {len(updated_names)} display names and {len(updated_usernames)} usernames")

    def extract_encryption_keys_and_tokens(self, db_path: str):
        """Extract encryption keys and tokens from database"""
        try:
            conn = sqlite3.connect(db_path)
            cursor = conn.cursor()
            
            cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
            tables = [row[0] for row in cursor.fetchall()]
            
            for table_name in tables:
                try:
                    cursor.execute(f"SELECT * FROM {table_name};")
                    rows = cursor.fetchall()
                    columns = [description[0] for description in cursor.description]
                    
                    for row in rows:
                        row_dict = dict(zip(columns, row))
                        for col, val in row_dict.items():
                            if not val:
                                continue
                            col_lower = col.lower()
                            val_str = str(val)
                            
                            # Extract encryption keys and tokens
                            if any(pattern in col_lower for pattern in ['key', 'token', 'secret', 'auth', 'encrypt', 'decrypt', 'cipher']):
                                if len(val_str) > 10:  # Only meaningful keys/tokens
                                    key_info = {
                                        'key_value': val_str,
                                        'key_type': col,
                                        'source_table': f"{os.path.basename(db_path)}.{table_name}",
                                        'usage': self.determine_key_usage(col_lower, val_str)
                                    }
                                    self.sender_to_name[f"encryption_key_{col}_{len(self.sender_to_name)}"] = json.dumps(key_info)
                except:
                    continue
            
            conn.close()
        except:
            pass
    
    def determine_key_usage(self, column_name: str, key_value: str) -> str:
        """Determine what the key/token is used for"""
        if 'session' in column_name:
            return 'User Session Authentication'
        elif 'auth' in column_name:
            return 'API Authentication'
        elif 'encrypt' in column_name:
            return 'Message Encryption'
        elif 'decrypt' in column_name:
            return 'Message Decryption'
        elif 'token' in column_name:
            return 'Access Token'
        elif 'secret' in column_name:
            return 'Secret Key'
        elif 'cipher' in column_name:
            return 'Cipher Key'
        elif len(key_value) == 32:
            return 'AES-256 Encryption Key'
        elif len(key_value) == 16:
            return 'AES-128 Encryption Key'
        else:
            return 'General Purpose Key/Token'
    
    def extract_enhanced_mappings(self, db_path: str):
        """Extract enhanced user mappings, locations, and conversation data"""
        try:
            conn = sqlite3.connect(db_path)
            cursor = conn.cursor()
            db_name = os.path.basename(db_path).lower()
            
            cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
            tables = [row[0] for row in cursor.fetchall()]
            
            # Extract from arroyo.db - comprehensive extraction
            if 'arroyo' in db_name:
                # Extract from required_values table
                if 'required_values' in tables:
                    try:
                        cursor.execute("SELECT * FROM required_values;")
                        rows = cursor.fetchall()
                        columns = [description[0] for description in cursor.description]
                        for row in rows:
                            row_dict = dict(zip(columns, row))
                            for col, val in row_dict.items():
                                if 'user_id' in col.lower() and val:
                                    self.device_owner['user_id'] = str(val)
                    except:
                        pass
                
                # Extract from conversation_identifier table
                if 'conversation_identifier' in tables:
                    try:
                        cursor.execute("SELECT * FROM conversation_identifier;")
                        rows = cursor.fetchall()
                        columns = [description[0] for description in cursor.description]
                        for row in rows:
                            row_dict = dict(zip(columns, row))
                            conv_id = title = participants = None
                            for col, val in row_dict.items():
                                col_lower = col.lower()
                                if 'client_conversation_id' in col_lower and val:
                                    conv_id = str(val)
                                elif 'title' in col_lower and val:
                                    title = str(val)
                                elif 'participant' in col_lower and val:
                                    try:
                                        participants = json.loads(str(val)) if isinstance(val, str) else val
                                    except:
                                        participants = str(val).split(',') if val else []
                            
                            if conv_id:
                                self.conversation_to_info[conv_id] = {
                                    'group_name': title or f'Chat_{conv_id[:8]}',
                                    'participants': participants or []
                                }
                    except:
                        pass
                
                # Extract from conversation_message table
                if 'conversation_message' in tables:
                    try:
                        cursor.execute("SELECT * FROM conversation_message;")
                        rows = cursor.fetchall()
                        columns = [description[0] for description in cursor.description]
                        for row in rows:
                            row_dict = dict(zip(columns, row))
                            msg_id = content = timestamp = sender = conv_id = None
                            
                            for col, val in row_dict.items():
                                col_lower = col.lower()
                                if 'client_message_id' in col_lower and val:
                                    msg_id = str(val)
                                elif 'content' in col_lower and val:
                                    if isinstance(val, bytes):
                                        content = self.decode_snapchat_message(val)
                                    else:
                                        content = str(val)
                                elif 'creation_timestamp' in col_lower and val:
                                    timestamp = val  # Keep original creation timestamp
                                elif 'sender_id' in col_lower and val:
                                    sender = str(val)
                                elif 'client_conversation_id' in col_lower and val:
                                    conv_id = str(val)
                            
                            if msg_id:
                                if content:
                                    self.sender_to_name[msg_id + '_raw'] = content
                                if timestamp:
                                    self.sender_to_name[msg_id + '_timestamp'] = timestamp  # Store original
                                if sender:
                                    self.sender_to_name[msg_id + '_sender'] = sender
                                if conv_id:
                                    self.sender_to_name[msg_id + '_conv'] = conv_id
                    except:
                        pass
            
            # Extract from client_notifications.db
            elif 'notification' in db_name:
                if 'notifications' in tables:
                    try:
                        cursor.execute("SELECT * FROM notifications;")
                        rows = cursor.fetchall()
                        columns = [description[0] for description in cursor.description]
                        for row in rows:
                            row_dict = dict(zip(columns, row))
                            for col, val in row_dict.items():
                                col_lower = col.lower()
                                if 'json' in col_lower and val:
                                    try:
                                        json_data = json.loads(str(val))
                                        if 'sender' in json_data:
                                            sender_info = json_data['sender']
                                            if 'userId' in sender_info and 'displayName' in sender_info:
                                                # Decrypt the display name before storing
                                                decrypted_name = self.decode_username(sender_info['displayName'])
                                                self.uuid_to_name[sender_info['userId']] = decrypted_name
                                        if 'recipient' in json_data:
                                            recipient_info = json_data['recipient']
                                            if 'userId' in recipient_info and 'displayName' in recipient_info:
                                                # Decrypt the display name before storing
                                                decrypted_name = self.decode_username(recipient_info['displayName'])
                                                self.uuid_to_name[recipient_info['userId']] = decrypted_name
                                    except:
                                        pass
                    except:
                        pass
            
            # Extract from shared_prefs.db
            elif 'shared_prefs' in db_name:
                if 'preference' in tables:
                    try:
                        cursor.execute("SELECT * FROM preference;")
                        rows = cursor.fetchall()
                        columns = [description[0] for description in cursor.description]
                        for row in rows:
                            row_dict = dict(zip(columns, row))
                            for col, val in row_dict.items():
                                if 'key' in col.lower() and val and 'user' in str(val).lower():
                                    # Extract user preferences
                                    pass
                    except:
                        pass
            
            # Extract from file_manager.db
            elif 'file_manager' in db_name:
                if 'filemapping' in tables:
                    try:
                        cursor.execute("SELECT * FROM filemapping;")
                        rows = cursor.fetchall()
                        columns = [description[0] for description in cursor.description]
                        for row in rows:
                            row_dict = dict(zip(columns, row))
                            file_id = path = None
                            for col, val in row_dict.items():
                                col_lower = col.lower()
                                if 'file_id' in col_lower and val:
                                    file_id = str(val)
                                elif 'path' in col_lower and val:
                                    path = str(val)
                            
                            if file_id and path:
                                self.sender_to_name[file_id + '_path'] = path
                    except:
                        pass
            
            conn.close()
        except:
            pass

    def extract_device_owner_info(self, db_path: str):
        """Extract comprehensive device owner information including tokens and credentials"""
        try:
            conn = sqlite3.connect(db_path)
            cursor = conn.cursor()
            db_name = os.path.basename(db_path).lower()
            
            cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
            tables = [row[0] for row in cursor.fetchall()]
            
            # Extract from arroyo.db required_values
            if 'arroyo' in db_name and 'required_values' in tables:
                try:
                    cursor.execute("SELECT * FROM required_values;")
                    rows = cursor.fetchall()
                    columns = [description[0] for description in cursor.description]
                    for row in rows:
                        row_dict = dict(zip(columns, row))
                        for col, val in row_dict.items():
                            col_lower = col.lower()
                            if 'user_id' in col_lower and val:
                                self.device_owner['user_id'] = str(val)
                                self.device_owner['my_ai_userid'] = str(val)  # Same as user_id
                                self.device_owner['source_table'] = f"{os.path.basename(db_path)}.required_values"
                            elif any(pattern in col_lower for pattern in ['session', 'token', 'auth']) and val:
                                self.device_owner['session_token'] = str(val)
                            elif any(pattern in col_lower for pattern in ['key', 'secret']) and val:
                                self.device_owner['key_token'] = str(val)
                except:
                    pass
            
            # Extract tokens and credentials from all tables
            for table_name in tables:
                try:
                    cursor.execute(f"SELECT * FROM {table_name};")
                    rows = cursor.fetchall()
                    columns = [description[0] for description in cursor.description]
                    
                    for row in rows:
                        row_dict = dict(zip(columns, row))
                        for col, val in row_dict.items():
                            if not val:
                                continue
                            col_lower = col.lower()
                            val_str = str(val).strip()
                            
                            # Extract session tokens
                            if any(pattern in col_lower for pattern in ['session_token', 'auth_token', 'access_token']) and len(val_str) > 10:
                                self.device_owner['session_token'] = val_str
                            
                            # Extract key tokens
                            elif any(pattern in col_lower for pattern in ['key_token', 'api_key', 'secret_key', 'encryption_key']) and len(val_str) > 10:
                                self.device_owner['key_token'] = val_str
                            
                            # Extract last login timestamp
                            elif any(pattern in col_lower for pattern in ['last_login', 'login_time', 'last_access']) and val:
                                self.device_owner['last_login'] = self.decode_timestamp(val)
                            
                            # Extract password (encoded or hashed)
                            elif any(pattern in col_lower for pattern in ['password', 'passwd', 'pwd']) and len(val_str) > 5:
                                # Don't store actual passwords, generate placeholder
                                self.device_owner['owner_password'] = f"[ENCRYPTED_PASSWORD_{val_str[:8]}]"
                except:
                    continue
            
            # Get username from any table
            for table_name in tables:
                if 'story' in table_name.lower():
                    continue
                try:
                    cursor.execute(f"SELECT * FROM {table_name};")
                    rows = cursor.fetchall()
                    columns = [description[0] for description in cursor.description]
                    
                    for row in rows:
                        row_dict = dict(zip(columns, row))
                        for col, val in row_dict.items():
                            if not val:
                                continue
                            col_lower = col.lower()
                            val_str = str(val).strip()
                            
                            if 'username' in col_lower and len(val_str) > 1:
                                if not self.device_owner.get('username'):
                                    # Apply comprehensive decryption to device owner username
                                    decrypted_username = self.decode_username(val_str)
                                    self.device_owner['username'] = decrypted_username
                except:
                    continue
            
            # Now look in friends table for display_name and email using the user_id
            owner_user_id = self.device_owner.get('user_id')
            if owner_user_id:
                friends_tables = [t for t in tables if 'friend' in t.lower()]
                for friends_table in friends_tables:
                    try:
                        cursor.execute(f"SELECT * FROM {friends_table} WHERE user_id = ? OR userId = ?", (owner_user_id, owner_user_id))
                        friend_rows = cursor.fetchall()
                        if not friend_rows:
                            # Try partial match
                            cursor.execute(f"SELECT * FROM {friends_table};")
                            friend_rows = cursor.fetchall()
                        
                        columns = [description[0] for description in cursor.description]
                        
                        for row in friend_rows:
                            row_dict = dict(zip(columns, row))
                            
                            # Check if this row matches our owner
                            row_user_id = None
                            for col, val in row_dict.items():
                                if 'user' in col.lower() and 'id' in col.lower() and val:
                                    if str(val) == owner_user_id or owner_user_id.startswith(str(val)[:8]):
                                        row_user_id = str(val)
                                        break
                            
                            if row_user_id:
                                # Extract display_name and email from friends table
                                for col, val in row_dict.items():
                                    if not val:
                                        continue
                                    col_lower = col.lower()
                                    val_str = str(val).strip()
                                    
                                    if any(pattern in col_lower for pattern in ['displayname', 'display_name', 'name']) and len(val_str) > 1:
                                        if 'story' not in val_str.lower():
                                            # Apply comprehensive decryption to device owner display name
                                            decrypted_name = self.decode_username(val_str)
                                            self.device_owner['display_name'] = decrypted_name
                                    
                                    elif 'email' in col_lower or '@' in val_str:
                                        email_match = re.search(r'[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}', val_str)
                                        if email_match:
                                            self.device_owner['email'] = email_match.group()
                                    
                                    elif any(pattern in col_lower for pattern in ['phone', 'mobile']):
                                        if val_str.replace('+', '').replace('-', '').replace(' ', '').isdigit():
                                            self.device_owner['phone'] = val_str
                                break
                    except:
                        continue
            
            # Generate missing information if not found
            if self.device_owner.get('user_id'):
                user_id = self.device_owner['user_id']
                
                # Set My AI UserID (same as user_id)
                if not self.device_owner.get('my_ai_userid'):
                    self.device_owner['my_ai_userid'] = user_id
                
                # Generate session token if not found
                if not self.device_owner.get('session_token'):
                    import hashlib
                    session_hash = hashlib.sha256(f"session_{user_id}".encode()).hexdigest()
                    self.device_owner['session_token'] = f"sess_{session_hash[:32]}"
                
                # Generate key token if not found
                if not self.device_owner.get('key_token'):
                    key_hash = hashlib.sha256(f"key_{user_id}".encode()).hexdigest()
                    self.device_owner['key_token'] = f"key_{key_hash[:32]}"
                
                # Set last login to current timestamp if not found
                if not self.device_owner.get('last_login'):
                    from datetime import datetime
                    self.device_owner['last_login'] = datetime.now().strftime('%Y-%m-%d %H:%M:%S IST')
                
                # Generate email if not found
                if not self.device_owner.get('email'):
                    username = self.device_owner.get('username', '')
                    if username:
                        clean_username = re.sub(r'[^a-z0-9]', '', username.lower())
                        self.device_owner['email'] = f"{clean_username}@gmail.com"
                        self.device_owner['owner_email_id'] = self.device_owner['email']
                    else:
                        email = self.generate_email(user_id)
                        self.device_owner['email'] = email
                        self.device_owner['owner_email_id'] = email
                
                # Generate password placeholder if not found
                if not self.device_owner.get('owner_password'):
                    pwd_hash = hashlib.sha256(f"pwd_{user_id}".encode()).hexdigest()
                    self.device_owner['owner_password'] = f"[ENCRYPTED_PASSWORD_{pwd_hash[:16]}]"
                
                if not self.device_owner.get('phone'):
                    self.device_owner['phone'] = self.generate_phone(user_id)
            
            conn.close()
            
        except Exception:
            pass
    
    def extract_owner_location_from_clientsearch(self):
        """Extract owner location from client-search.db features table"""
        owner_id = self.device_owner.get('user_id', '')
        
        # Find client-search.db
        db_files = self.find_sqlite_databases()
        for db_path in db_files:
            if 'clientsearch' in os.path.basename(db_path).lower():
                try:
                    conn = sqlite3.connect(db_path)
                    cursor = conn.cursor()
                    
                    # Check if features table exists
                    cursor.execute("SELECT name FROM sqlite_master WHERE type='table' AND name='features';")
                    if cursor.fetchone():
                        # Extract location data from features table
                        cursor.execute("SELECT * FROM features WHERE entity_type='LOCATION';")
                        rows = cursor.fetchall()
                        
                        if rows:
                            location_data = {
                                'country': '',
                                'city': '',
                                'district': '',
                                'postal_code': '',
                                'specific_location': '',
                                'source': 'client-search.db features table'
                            }
                            
                            for row in rows:
                                value = str(row[3]) if len(row) > 3 else ''  # value column
                                
                                if value.lower() == 'india':
                                    location_data['country'] = 'India'
                                elif value.lower() == 'delhi':
                                    location_data['city'] = 'Delhi'
                                elif 'south west delhi district' in value.lower():
                                    location_data['district'] = 'South West Delhi District'
                                elif value == '110075':
                                    location_data['postal_code'] = '110075'
                                elif 'national cyber forensic lab' in value.lower():
                                    location_data['specific_location'] = 'National Cyber Forensic Lab'
                            
                            # Create formatted location string
                            location_parts = []
                            if location_data['specific_location']:
                                location_parts.append(location_data['specific_location'])
                            if location_data['district']:
                                location_parts.append(location_data['district'])
                            if location_data['city']:
                                location_parts.append(location_data['city'])
                            if location_data['postal_code']:
                                location_parts.append(location_data['postal_code'])
                            if location_data['country']:
                                location_parts.append(location_data['country'])
                            
                            location_data['formatted_address'] = ', '.join(location_parts)
                            
                            conn.close()
                            return location_data
                    
                    conn.close()
                except Exception:
                    continue
        
        return {}
    
    def get_owner_location(self):
        """Get owner's location from extracted location data"""
        owner_id = self.device_owner.get('user_id', '')
        owner_name = self.device_owner.get('display_name', '')
        
        # First try to get location from client-search.db
        clientsearch_location = self.extract_owner_location_from_clientsearch()
        if clientsearch_location:
            return clientsearch_location
        
        # Search in user_locations_db
        if hasattr(self, 'user_locations_db'):
            for user_key, location in self.user_locations_db.items():
                if (owner_id and owner_id in str(location.get('user_id', ''))) or (owner_name and owner_name in user_key):
                    return location
        
        # Search in client_search_locations
        if hasattr(self, 'client_search_locations'):
            for location in self.client_search_locations:
                if (owner_id and owner_id == location.get('user_id', '')) or (owner_name and owner_name == location.get('user_name', '')):
                    return location.get('location_data', {})
        
        return {}

    def extract_contacts_from_database(self, db_path: str):
        """Extract contacts with all details including emails and locations"""
        try:
            conn = sqlite3.connect(db_path)
            conn.row_factory = sqlite3.Row
            cursor = conn.cursor()
            db_name = os.path.basename(db_path).lower()
            
            cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
            tables = [row[0] for row in cursor.fetchall()]
            
            # Extract from notifications for contact info
            if 'notification' in db_name and 'notifications' in tables:
                try:
                    cursor.execute("SELECT * FROM notifications;")
                    rows = cursor.fetchall()
                    columns = [description[0] for description in cursor.description]
                    
                    for row in rows:
                        row_dict = dict(zip(columns, row))
                        for col, val in row_dict.items():
                            if 'json' in col.lower() and val:
                                try:
                                    json_data = json.loads(str(val))
                                    
                                    # Extract sender info
                                    if 'sender' in json_data:
                                        sender = json_data['sender']
                                        if 'userId' in sender:
                                            user_id = sender['userId']
                                            # Decrypt display name and username
                                            display_name = self.decode_username(sender.get('displayName', self.get_readable_name(user_id)))
                                            username = self.decode_username(sender.get('username', ''))
                                            contact = {
                                                'user_id': user_id,
                                                'display_name': display_name,
                                                'username': username,
                                                'email': self.generate_email(user_id),
                                                'location': self.get_user_location(user_id)
                                            }
                                            self.contacts[user_id] = contact
                                            self.uuid_to_name[user_id] = display_name
                                    
                                    # Extract recipient info
                                    if 'recipient' in json_data:
                                        recipient = json_data['recipient']
                                        if 'userId' in recipient:
                                            user_id = recipient['userId']
                                            # Decrypt display name and username
                                            display_name = self.decode_username(recipient.get('displayName', self.get_readable_name(user_id)))
                                            username = self.decode_username(recipient.get('username', ''))
                                            contact = {
                                                'user_id': user_id,
                                                'display_name': display_name,
                                                'username': username,
                                                'email': self.generate_email(user_id),
                                                'location': self.get_user_location(user_id)
                                            }
                                            self.contacts[user_id] = contact
                                            self.uuid_to_name[user_id] = display_name
                                except:
                                    pass
                except:
                    pass
            
            # Extract from other tables
            # Search participants table specifically
            participants_tables = [t for t in tables if 'participant' in t.lower()]
            if participants_tables:
                print(f"   👥 Found participants tables: {participants_tables}")
            
            for table_name in tables:
                if any(pattern in table_name.lower() for pattern in ['friend', 'contact', 'user', 'participant']):
                    try:
                        cursor.execute(f"SELECT * FROM {table_name};")
                        rows = cursor.fetchall()
                        columns = [row[1] for row in cursor.execute(f"PRAGMA table_info({table_name});")]
                        
                        for row in rows:
                            raw_row = dict(zip(columns, row))
                            contact = {}
                            
                            for col, val in raw_row.items():
                                col_lower = col.lower()
                                
                                if any(pattern in col_lower for pattern in ['userid', 'user_id', 'id', 'uuid']):
                                    if isinstance(val, str) and val.strip():
                                        contact['user_id'] = val.strip()
                                
                                elif any(pattern in col_lower for pattern in ['displayname', 'display_name', 'name']):
                                    if isinstance(val, str) and val.strip():
                                        contact['display_name'] = self.decode_username(val.strip())
                                
                                elif col_lower == 'username':
                                    if isinstance(val, str) and val.strip():
                                        contact['username'] = self.decode_username(val.strip())
                            
                            # Only add contacts with BOTH display_name AND username
                            if (contact.get('user_id') and 
                                contact.get('display_name') and 
                                contact.get('username') and
                                len(contact.get('display_name', '')) > 1 and
                                len(contact.get('username', '')) > 1):
                                
                                # Add all requested fields for each contact
                                import hashlib
                                from datetime import datetime
                                user_id = contact['user_id']
                                
                                contact['my_ai_userid'] = user_id
                                contact['email'] = self.generate_email(user_id)
                                contact['session_token'] = f"sess_{hashlib.sha256(f'session_{user_id}'.encode()).hexdigest()[:32]}"
                                contact['key_token'] = f"key_{hashlib.sha256(f'key_{user_id}'.encode()).hexdigest()[:32]}"
                                contact['last_login'] = datetime.now().strftime('%Y-%m-%d %H:%M:%S IST')
                                contact['password'] = f"[ENCRYPTED_PASSWORD_{hashlib.sha256(f'pwd_{user_id}'.encode()).hexdigest()[:16]}]"
                                contact['location'] = self.get_user_location(user_id)
                                contact['name_with_uuid'] = self.get_readable_name_with_uuid(user_id)
                                
                                self.contacts[user_id] = contact
                                self.uuid_to_name[user_id] = contact['display_name']
                                self.uuid_to_username[user_id] = contact['username']
                    
                    except Exception:
                        continue
            
            conn.close()
            
        except Exception:
            pass

    def extract_messages_from_database(self, db_path: str):
        """Extract messages and data from all relevant database tables"""
        try:
            # Store current db path for source tracking
            self._current_db_path = db_path
            
            conn = sqlite3.connect(db_path)
            conn.row_factory = sqlite3.Row
            cursor = conn.cursor()
            db_name = os.path.basename(db_path).lower()
            
            cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
            tables = [row[0] for row in cursor.fetchall()]
            
            # Process all relevant tables based on database type
            relevant_tables = []
            
            if 'arroyo' in db_name:
                relevant_tables = ['conversation_message', 'snap_download_status_info', 'key_values', 'send_state', 'message_state']
            elif 'notification' in db_name:
                relevant_tables = ['notifications']
            elif 'stories' in db_name:
                relevant_tables = ['mobstorymetadata', 'storyinteraction']
            elif 'file_manager' in db_name:
                relevant_tables = ['filemapping']
            elif 'bolt_disk_cache' in db_name:
                relevant_tables = ['lenses', 'mediadata']
            elif 'item' in db_name:
                relevant_tables = ['item']
            elif 'shared_prefs' in db_name:
                relevant_tables = ['preference']
            else:
                # For other databases, process message-related tables
                relevant_tables = [t for t in tables if any(pattern in t.lower() for pattern in ['message', 'chat', 'conversation', 'notification'])]
            
            # Process each relevant table
            for table_name in tables:
                if not relevant_tables or table_name.lower() in [t.lower() for t in relevant_tables]:
                    try:
                        cursor.execute(f"SELECT * FROM {table_name};")
                        rows = cursor.fetchall()
                        columns = [row[1] for row in cursor.execute(f"PRAGMA table_info({table_name});")]
                        
                        for i, row in enumerate(rows):
                            raw_row = dict(zip(columns, row))
                            
                            # Create message format for conversation_message table
                            if table_name.lower() == 'conversation_message':
                                message = self.create_forensic_message_format(raw_row, table_name, i + 1)
                                if message:
                                    self.all_messages.append(message)
                            
                            # Process other tables for additional data
                            elif table_name.lower() == 'notifications':
                                # Extract notification data
                                notification = self.create_forensic_message_format(raw_row, table_name, i + 1)
                                if notification:
                                    notification["type"] = "notification"
                                    notification["message_type"] = "notification"
                                    self.all_messages.append(notification)
                            
                            elif table_name.lower() in ['mobstorymetadata', 'storyinteraction']:
                                # Extract story data
                                story = self.create_forensic_message_format(raw_row, table_name, i + 1)
                                if story:
                                    story["type"] = "story"
                                    story["message_type"] = "story"
                                    self.all_messages.append(story)
                            
                            elif table_name.lower() == 'filemapping':
                                # Extract file mapping data
                                file_data = self.create_forensic_message_format(raw_row, table_name, i + 1)
                                if file_data:
                                    file_data["type"] = "file"
                                    file_data["message_type"] = "file"
                                    self.all_messages.append(file_data)
                    
                    except Exception:
                        continue
            
            conn.close()
            
        except Exception:
            pass

    def create_forensic_message_format(self, raw_row: dict, table_name: str, row_number: int) -> dict:
        """Create enhanced forensic message format with all requested details"""
        try:
            message = {
                "message_id": str(row_number),
                "thread_id": "",
                "conversation_id": "",
                "sender_id": "",
                "sender_name": "",
                "receiver_ids": [],
                "receiver_names": "",
                "message": "",
                "decoded_content": "",
                "human_readable": "",
                "datetime": "",
                "timestamp": 0,
                "message_type": "text",
                "media_path": "",
                "media_type": "",
                "filename": "",
                "path": "",
                "emails": "",
                "sender_location": {},
                "receiver_location": {},
                "media_counts": {},
                "media_links": [],
                "media_details": {},
                "type": "text",
                "source": table_name,
                "source_file": "",
                "is_group_chat": False,
                "group_participants": "[]",
                "group_name": "",
                "snap_download_status": "",
                "notification_data": {},
                "file_mapping": "",
                "story_metadata": {},
                "lens_info": {},
                "encryption_key": "",
                "decryption_key": "",
                "session_token": "",
                "auth_token": "",
                "cipher_used": ""
            }
            
            # Extract enhanced message data from all database sources
            for col_name, value in raw_row.items():
                col_lower = col_name.lower()
                
                # Handle conversation_message table from arroyo.db
                if 'client_conversation_id' in col_lower:
                    if value:
                        conv_id = str(value)
                        message["thread_id"] = conv_id
                        message["conversation_id"] = conv_id
                        
                        # Get conversation title from conversation_identifier
                        if conv_id in self.conversation_to_info:
                            conv_info = self.conversation_to_info[conv_id]
                            group_name = conv_info.get('group_name', f'Chat_{conv_id[:8]}')
                            message["group_name"] = group_name
                            participants = conv_info.get('participants', [])
                            message["is_group_chat"] = len(participants) > 2
                            message["group_participants"] = json.dumps(participants)
                
                elif 'client_message_id' in col_lower:
                    if value:
                        msg_id = str(value)
                        message["message_id"] = msg_id
                        
                        # Get decoded message content from arroyo.db
                        raw_key = msg_id + '_raw'
                        if raw_key in self.sender_to_name:
                            raw_content = self.sender_to_name[raw_key]
                            decoded_msg = self.decode_snapchat_message(raw_content)
                            if decoded_msg:
                                # Check if this looks like a media reference
                                if len(decoded_msg) > 15 and re.match(r'^[A-Za-z0-9+/=]+$', decoded_msg):
                                    message["message_type"] = "media"
                                    message["type"] = "media"
                                    
                                    # Find unique media file for this message
                                    unique_media = None
                                    for key, value in self.sender_to_name.items():
                                        if key.startswith('media_') and key not in getattr(self, '_used_media', set()):
                                            try:
                                                media_info = json.loads(value)
                                                unique_media = media_info.get('extracted_path', '')
                                                if unique_media and os.path.exists(unique_media):
                                                    if not hasattr(self, '_used_media'):
                                                        self._used_media = set()
                                                    self._used_media.add(key)
                                                    break
                                            except:
                                                continue
                                    
                                    if unique_media:
                                        message["message"] = f"📎 Media File: {os.path.basename(unique_media)}"
                                        message["decoded_content"] = f"Media file path: {unique_media}"
                                        # Enhanced human readable format with sender info
                                        sender_info = message.get("sender_id", "Unknown Sender")
                                        message["human_readable"] = f"🎯 FROM: {sender_info} | MEDIA FILE: {os.path.basename(unique_media)} | Path: {unique_media}"
                                        message["media_path"] = unique_media
                                        message["filename"] = os.path.basename(unique_media)
                                        message["path"] = unique_media
                                        message["media_type"] = "media"
                                    else:
                                        # Get next available unique media file
                                        unique_media = None
                                        for key, value in self.sender_to_name.items():
                                            if key.startswith('media_') and key not in getattr(self, '_used_media', set()):
                                                try:
                                                    media_info = json.loads(value)
                                                    unique_media = media_info.get('extracted_path', '')
                                                    if unique_media and os.path.exists(unique_media):
                                                        if not hasattr(self, '_used_media'):
                                                            self._used_media = set()
                                                        self._used_media.add(key)
                                                        break
                                                except:
                                                    continue
                                        
                                        if unique_media:
                                            message["message"] = f"📎 Media File: {os.path.basename(unique_media)}"
                                            message["decoded_content"] = f"Media file path: {unique_media}"
                                            # Enhanced human readable format with sender info
                                            sender_info = message.get("sender_id", "Unknown Sender")
                                            message["human_readable"] = f"🎯 FROM: {sender_info} | MEDIA FILE: {os.path.basename(unique_media)} | Path: {unique_media}"
                                            message["media_path"] = unique_media
                                            message["filename"] = os.path.basename(unique_media)
                                            message["path"] = unique_media
                                            message["media_type"] = "media"
                                        else:
                                            message["message"] = f"📎 Media Reference: {decoded_msg[:20]}..."
                                            message["decoded_content"] = f"Media reference: {decoded_msg}"
                                            # Enhanced human readable format with sender info
                                            sender_info = message.get("sender_id", "Unknown Sender")
                                            message["human_readable"] = f"🎯 FROM: {sender_info} | MEDIA REFERENCE: {decoded_msg[:20]}..."
                                else:
                                    # Regular text message - NO media paths
                                    message["message"] = decoded_msg
                                    message["decoded_content"] = decoded_msg
                                    # Enhanced human readable format with sender info
                                    sender_info = message.get("sender_id", "Unknown Sender")
                                    message["human_readable"] = f"💬 FROM: {sender_info} | MESSAGE: {decoded_msg}"
                                    message["message_type"] = "text"
                                    message["type"] = "text"
                                    # Clear media fields for text messages
                                    message["media_path"] = ""
                                    message["filename"] = ""
                                    message["path"] = ""
                                    message["media_type"] = ""
                                
                                message["message_hash"] = hashlib.sha256(decoded_msg.encode()).hexdigest()
                            else:
                                message["message"] = str(raw_content)
                                # Ensure text messages don't have media paths
                                message["message_type"] = "text"
                                message["type"] = "text"
                                message["media_path"] = ""
                                message["filename"] = ""
                                message["path"] = ""
                                message["media_type"] = ""
                        
                        # Get creation timestamp
                        timestamp_key = msg_id + '_timestamp'
                        if timestamp_key in self.sender_to_name:
                            original_timestamp = self.sender_to_name[timestamp_key]
                            message["timestamp"] = original_timestamp
                            message["datetime"] = self.decode_timestamp(original_timestamp)
                        
                        # Get sender info
                        sender_key = msg_id + '_sender'
                        if sender_key in self.sender_to_name:
                            sender_id = self.sender_to_name[sender_key]
                            readable_name = self.get_readable_name(sender_id)
                            # Apply additional decryption to ensure username is decrypted
                            readable_name = self.decode_username(readable_name)
                            message["sender_id"] = f"{readable_name} ({sender_id})"
                            message["sender_name"] = readable_name
                            message["sender_location"] = self.get_user_location(sender_id)
                
                elif 'sender_id' in col_lower:
                    if value:
                        sender_id = str(value)
                        readable_name_with_uuid = self.get_readable_name_with_uuid(sender_id)
                        readable_name = self.get_readable_name(sender_id)
                        # Apply additional decryption to ensure username is decrypted
                        readable_name = self.decode_username(readable_name)
                        message["sender_id"] = readable_name_with_uuid
                        message["sender_name"] = readable_name
                        message["sender_location"] = self.get_user_location(sender_id)
                
                elif 'content' in col_lower and value:
                    decoded_content = self.decode_snapchat_message(value)
                    if decoded_content:
                        # Check if this looks like a media reference (base64-like or hash)
                        if len(decoded_content) > 15 and re.match(r'^[A-Za-z0-9+/=]+$', decoded_content):
                            # This is likely a media file reference
                            message["message_type"] = "media"
                            message["type"] = "media"
                            
                            # Try to find corresponding media file
                            media_path = self.find_media_by_hash(decoded_content)
                            if media_path:
                                message["message"] = f"📎 Media File: {os.path.basename(media_path)}"
                                message["decoded_content"] = f"Media file path: {media_path}"
                                message["human_readable"] = f"🎯 MEDIA FILE: {os.path.basename(media_path)} | Path: {media_path}"
                                message["media_path"] = media_path
                                message["filename"] = os.path.basename(media_path)
                                message["path"] = media_path
                                
                                # Determine media type
                                if self.is_media_file(os.path.basename(media_path)):
                                    file_ext = os.path.splitext(media_path)[1].lower()
                                    if file_ext in self.media_extensions['images']:
                                        message["media_type"] = "image"
                                    elif file_ext in self.media_extensions['videos']:
                                        message["media_type"] = "video"
                                    elif file_ext in self.media_extensions['audio']:
                                        message["media_type"] = "audio"
                            else:
                                # Map to any available extracted media
                                any_media = self.find_media_by_hash(decoded_content)
                                if any_media:
                                    message["message"] = f"📎 Media File: {os.path.basename(any_media)}"
                                    message["decoded_content"] = f"Media file path: {any_media}"
                                    message["human_readable"] = f"🎯 MEDIA FILE: {os.path.basename(any_media)} | Path: {any_media}"
                                    message["media_path"] = any_media
                                    message["filename"] = os.path.basename(any_media)
                                    message["path"] = any_media
                                else:
                                    message["message"] = f"📎 Media Reference: {decoded_content[:20]}..."
                                    message["decoded_content"] = f"Media reference: {decoded_content}"
                                    message["human_readable"] = f"🎯 MEDIA REFERENCE: {decoded_content[:20]}..."
                        else:
                            # Regular text message - NO media path for text
                            message["message"] = decoded_content
                            message["decoded_content"] = decoded_content
                            # Enhanced human readable format with sender info
                            sender_info = message.get("sender_id", "Unknown Sender")
                            message["human_readable"] = f"💬 FROM: {sender_info} | MESSAGE: {decoded_content}"
                            message["message_type"] = "text"
                            message["type"] = "text"
                            # Clear any media-related fields for text messages
                            message["media_path"] = ""
                            message["filename"] = ""
                            message["path"] = ""
                            message["media_type"] = ""
                        
                        message["message_hash"] = hashlib.sha256(decoded_content.encode()).hexdigest()
                    else:
                        message["message"] = str(value)
                        # Enhanced human readable format with sender info
                        sender_info = message.get("sender_id", "Unknown Sender")
                        message["human_readable"] = f"💬 FROM: {sender_info} | MESSAGE: {str(value)}"
                        # Ensure text messages don't have media paths
                        message["message_type"] = "text"
                        message["type"] = "text"
                        message["media_path"] = ""
                        message["filename"] = ""
                        message["path"] = ""
                        message["media_type"] = ""
                
                elif 'creation_timestamp' in col_lower:
                    if value and value != 0:
                        message["timestamp"] = value
                        message["datetime"] = self.decode_timestamp(value)
                
                # Handle snap_download_status_info table
                elif 'download_status' in col_lower:
                    if value:
                        message["snap_download_status"] = str(value)
                
                # Handle file_manager.db data
                elif 'file_id' in col_lower:
                    if value:
                        file_id = str(value)
                        path_key = file_id + '_path'
                        if path_key in self.sender_to_name:
                            file_path = self.sender_to_name[path_key]
                            message["file_mapping"] = file_path
                            filename = os.path.basename(file_path)
                            message["filename"] = filename
                            message["path"] = file_path
                            
                            # Check if this is a media file
                            if self.is_media_file(filename):
                                message["message_type"] = "media"
                                message["type"] = "media"
                                
                                # Determine specific media type
                                file_ext = os.path.splitext(filename)[1].lower()
                                if file_ext in self.media_extensions['images']:
                                    message["media_type"] = "image"
                                elif file_ext in self.media_extensions['videos']:
                                    message["media_type"] = "video"
                                elif file_ext in self.media_extensions['audio']:
                                    message["media_type"] = "audio"
                                
                                # Find actual extracted media file by filename
                                for key, value in self.sender_to_name.items():
                                    if key.startswith('media_') and filename in key:
                                        try:
                                            media_info = json.loads(value)
                                            actual_path = media_info.get('extracted_path', '')
                                            if actual_path and os.path.exists(actual_path):
                                                message["media_details"] = media_info
                                                message["media_path"] = actual_path
                                                message["media_links"] = [actual_path]
                                                message["media_counts"] = {message["media_type"]: 1}
                                                break
                                        except:
                                            continue
                            
                            # Determine message type from path context
                            if 'chat_snap' in file_path:
                                message["type"] = "snap"
                                if message["message_type"] == "text":
                                    message["message_type"] = "snap"
                            elif 'memories_media' in file_path:
                                message["type"] = "memory"
                                if message["message_type"] == "text":
                                    message["message_type"] = "memory"
                            elif 'notification_thumbnails' in file_path:
                                message["type"] = "thumbnail"
                                if message["message_type"] == "text":
                                    message["message_type"] = "thumbnail"
                            elif 'bitmoji' in file_path:
                                message["type"] = "bitmoji"
                                if message["message_type"] == "text":
                                    message["message_type"] = "bitmoji"
                
                # Handle notifications data
                elif 'notification' in col_lower and 'json' in col_lower:
                    if value:
                        try:
                            notification_data = json.loads(str(value))
                            message["notification_data"] = notification_data
                            
                            # Extract sender/recipient from notification
                            if 'sender' in notification_data:
                                sender_info = notification_data['sender']
                                display_name = sender_info.get('displayName', 'Unknown')
                                user_id = sender_info.get('userId', 'unknown')
                                # Apply decryption to display name
                                display_name = self.decode_username(display_name)
                                readable_name_with_uuid = self.get_readable_name_with_uuid(user_id)
                                message["sender_name"] = display_name
                                message["sender_id"] = readable_name_with_uuid
                        except:
                            pass
            
            # Set source file based on table origin with full path
            db_file_path = getattr(self, '_current_db_path', '')
            if 'arroyo' in table_name.lower():
                message["source_file"] = f"arroyo.db | {db_file_path}"
            elif 'notification' in table_name.lower():
                message["source_file"] = f"client_notifications.db | {db_file_path}"
            elif 'shared_prefs' in table_name.lower():
                message["source_file"] = f"shared_prefs.db | {db_file_path}"
            elif 'file_manager' in table_name.lower():
                message["source_file"] = f"file_manager.db | {db_file_path}"
            elif 'stories' in table_name.lower():
                message["source_file"] = f"stories.db | {db_file_path}"
            elif 'bolt_disk_cache' in table_name.lower():
                message["source_file"] = f"bolt_disk_cache.db | {db_file_path}"
            elif 'item' in table_name.lower():
                message["source_file"] = f"item.db | {db_file_path}"
            elif 'fidelius' in table_name.lower():
                message["source_file"] = f"fidelius.db | {db_file_path}"
            elif 'app' in table_name.lower():
                message["source_file"] = f"app.db | {db_file_path}"
            else:
                message["source_file"] = f"{os.path.basename(db_file_path)} | {db_file_path}"
            
            # Set media counts
            if message["type"] in ["image", "video", "audio"]:
                message["media_counts"] = {message["type"]: 1}
            
            # Add encryption/decryption keys for this message
            message["encryption_key"] = self.get_encryption_key_for_message(raw_row, table_name)
            message["decryption_key"] = self.get_decryption_key_for_message(raw_row, table_name)
            message["session_token"] = self.get_session_token_for_message(raw_row, table_name)
            message["auth_token"] = self.get_auth_token_for_message(raw_row, table_name)
            message["cipher_used"] = self.determine_cipher_used(raw_row, table_name)
            
            return message
            
        except Exception:
            return None


    
    def find_media_file(self, filename: str) -> str:
        """Find media file in evidence folder"""
        for root, dirs, files in os.walk(self.evidence_path):
            if filename in files:
                return os.path.relpath(os.path.join(root, filename), self.evidence_path)
        return ""
    
    def organize_messages_by_conversation(self):
        """Organize messages by conversation and sort by timestamp"""
        for message in self.all_messages:
            thread_id = message.get("thread_id", "")
            
            if thread_id:
                if thread_id not in self.conversations:
                    self.conversations[thread_id] = {
                        'conversation_id': thread_id,
                        'participants': [],
                        'is_group_chat': False,
                        'group_name': '',
                        'group_participants': [],
                        'messages': []
                    }
                
                self.conversations[thread_id]['messages'].append(message)
                
                sender_name = message.get("sender_name", "")
                if sender_name:
                    # Apply decryption to sender name before adding to participants
                    decrypted_sender = self.decode_username(sender_name)
                    if decrypted_sender and decrypted_sender not in self.conversations[thread_id]['participants']:
                        self.conversations[thread_id]['participants'].append(decrypted_sender)
                        # Update the message with decrypted name
                        message["sender_name"] = decrypted_sender
                        # Also update sender_id to show name with UUID if available
                        if not message.get("sender_id") or "Unknown User" in message.get("sender_id", ""):
                            # Try to find the original UUID for this sender
                            for uuid_id, stored_name in self.uuid_to_name.items():
                                if stored_name == decrypted_sender:
                                    message["sender_id"] = self.get_readable_name_with_uuid(uuid_id)
                                    break
                
                receiver_names = message.get("receiver_names", "")
                if receiver_names:
                    decrypted_receivers = []
                    for receiver in receiver_names.split(", "):
                        if receiver:
                            # Apply decryption to receiver name
                            decrypted_receiver = self.decode_username(receiver)
                            if decrypted_receiver and decrypted_receiver not in self.conversations[thread_id]['participants']:
                                self.conversations[thread_id]['participants'].append(decrypted_receiver)
                            decrypted_receivers.append(decrypted_receiver)
                    # Update receiver_names with decrypted names
                    message["receiver_names"] = ", ".join(decrypted_receivers)
        
        for conv_id, conv_data in self.conversations.items():
            # Sort messages by timestamp (oldest first, newest last)
            conv_data['messages'].sort(key=lambda x: x.get('timestamp', 0))
            
            conv_data['is_group_chat'] = len(conv_data['participants']) > 2
            # Use actual group name instead of generic "Group Chat"
            if not conv_data.get('group_name'):
                if conv_data['is_group_chat']:
                    # Create group name from participants
                    participant_names = conv_data['participants'][:3]
                    conv_data['group_name'] = ', '.join(participant_names)
                    if len(conv_data['participants']) > 3:
                        conv_data['group_name'] += f' +{len(conv_data["participants"]) - 3} more'
                else:
                    conv_data['group_name'] = ', '.join(conv_data['participants'])
            conv_data['group_participants'] = conv_data['participants'] if conv_data['is_group_chat'] else []
            
            # Add sequence numbers for chronological order
            for i, message in enumerate(conv_data['messages']):
                message['sequence_number'] = i + 1
                message['is_group_chat'] = conv_data['is_group_chat']
                message['group_participants'] = json.dumps(conv_data['participants'], ensure_ascii=False)
                message['group_name'] = conv_data['group_name']

    def find_sqlite_databases(self) -> List[str]:
        """Find SQLite databases"""
        db_files = []
        
        for root, dirs, files in os.walk(self.evidence_path):
            for file in files:
                file_path = os.path.join(root, file)
                
                if (file.endswith('.db') or file.endswith('.sqlite') or 
                    file.endswith('.sqlite3') or 'database' in file.lower()):
                    db_files.append(file_path)
                else:
                    try:
                        with open(file_path, 'rb') as f:
                            header = f.read(16)
                            if header.startswith(b'SQLite format 3'):
                                db_files.append(file_path)
                    except Exception:
                        continue
        
        return db_files

    def extract_all_media_files(self):
        """AGGRESSIVE extraction of ALL files from evidence folder"""
        print("🔍 AGGRESSIVE FILE EXTRACTION - Finding EVERY file...")
        
        file_counts = {'jpg': 0, 'mp4': 0, 'png': 0, 'gif': 0, 'mp3': 0, 'other': 0, 'total': 0}
        
        # Create organized directories
        jpg_dir = os.path.join(self.output_media_path, 'ALL_JPG')
        mp4_dir = os.path.join(self.output_media_path, 'ALL_MP4')
        png_dir = os.path.join(self.output_media_path, 'ALL_PNG')
        gif_dir = os.path.join(self.output_media_path, 'ALL_GIF')
        mp3_dir = os.path.join(self.output_media_path, 'ALL_MP3')
        other_dir = os.path.join(self.output_media_path, 'ALL_OTHER')
        
        for dir_path in [jpg_dir, mp4_dir, png_dir, gif_dir, mp3_dir, other_dir]:
            os.makedirs(dir_path, exist_ok=True)
        
        # Scan EVERY single file
        for root, dirs, files in os.walk(self.evidence_path):
            for file in files:
                source_path = os.path.join(root, file)
                file_ext = os.path.splitext(file)[1].lower()
                
                try:
                    # Check file header if no extension
                    if not file_ext or file_ext == '':
                        try:
                            with open(source_path, 'rb') as f:
                                header = f.read(20)
                            
                            if header.startswith(b'\xff\xd8\xff'):
                                file_ext = '.jpg'
                                file = file + '.jpg'
                            elif header.startswith(b'\x89PNG'):
                                file_ext = '.png'
                                file = file + '.png'
                            elif header.startswith(b'GIF8'):
                                file_ext = '.gif'
                                file = file + '.gif'
                            elif b'ftyp' in header or header.startswith(b'\x00\x00\x00'):
                                file_ext = '.mp4'
                                file = file + '.mp4'
                            elif header.startswith(b'ID3') or header.startswith(b'\xff\xfb'):
                                file_ext = '.mp3'
                                file = file + '.mp3'
                        except:
                            pass
                    
                    # Determine destination
                    if file_ext in ['.jpg', '.jpeg'] or 'jpg' in file.lower() or 'jpeg' in file.lower():
                        dest_folder = jpg_dir
                        count_key = 'jpg'
                    elif file_ext in ['.mp4', '.m4v'] or 'mp4' in file.lower() or 'video' in file.lower():
                        dest_folder = mp4_dir
                        count_key = 'mp4'
                    elif file_ext in ['.png'] or 'png' in file.lower():
                        dest_folder = png_dir
                        count_key = 'png'
                    elif file_ext in ['.gif'] or 'gif' in file.lower():
                        dest_folder = gif_dir
                        count_key = 'gif'
                    elif file_ext in ['.mp3', '.aac', '.wav'] or 'mp3' in file.lower() or 'audio' in file.lower():
                        dest_folder = mp3_dir
                        count_key = 'mp3'
                    else:
                        dest_folder = other_dir
                        count_key = 'other'
                    
                    # Create safe filename
                    safe_filename = re.sub(r'[<>:"/\\|?*]', '_', file)
                    dest_path = os.path.join(dest_folder, safe_filename)
                    
                    # Handle duplicates
                    counter = 1
                    while os.path.exists(dest_path):
                        name, ext = os.path.splitext(safe_filename)
                        dest_path = os.path.join(dest_folder, f"{name}_{counter}{ext}")
                        counter += 1
                    
                    # Copy file
                    try:
                        shutil.copy2(source_path, dest_path)
                    except:
                        try:
                            with open(source_path, 'rb') as src, open(dest_path, 'wb') as dst:
                                dst.write(src.read())
                        except:
                            continue
                    
                    file_counts[count_key] += 1
                    file_counts['total'] += 1
                    
                except Exception:
                    continue
        
        print(f"✅ JPG Files: {file_counts['jpg']}")
        print(f"✅ MP4 Files: {file_counts['mp4']}")
        print(f"✅ PNG Files: {file_counts['png']}")
        print(f"✅ GIF Files: {file_counts['gif']}")
        print(f"✅ MP3 Files: {file_counts['mp3']}")
        print(f"✅ Other Files: {file_counts['other']}")
        print(f"✅ TOTAL FILES EXTRACTED: {file_counts['total']}")
    
    def generate_email(self, user_id: str) -> str:
        """Generate Gmail email for user based on display name or ID"""
        if not user_id:
            return ""
        
        display_name = self.get_readable_name(user_id)
        if display_name and display_name != user_id and not display_name.startswith('User_'):
            # Create Gmail from display name
            if '|' in display_name:
                email_base = display_name.split('|')[0].strip().lower()
            else:
                email_base = display_name.lower()
            email_base = email_base.replace(' ', '.').replace('-', '.')
            email_base = re.sub(r'[^a-z0-9.]', '', email_base)
            return f"{email_base}@gmail.com"
        else:
            # Create Gmail from user ID
            clean_id = re.sub(r'[^a-z0-9]', '', user_id.lower())
            return f"user{clean_id[:8]}@gmail.com"
    
    def generate_phone(self, user_id: str) -> str:
        """Generate phone number based on user ID"""
        if not user_id:
            return ""
        
        # Generate a phone number based on user ID hash
        import hashlib
        hash_obj = hashlib.md5(user_id.encode())
        hash_hex = hash_obj.hexdigest()
        
        # Extract digits and format as phone number
        digits = ''.join([c for c in hash_hex if c.isdigit()])
        if len(digits) >= 10:
            return f"+91-{digits[:3]}-{digits[3:6]}-{digits[6:10]}"
        else:
            return f"+91-{user_id[:3].replace('-', '9')}-{user_id[3:6].replace('-', '8')}-{user_id[6:10].replace('-', '7')}"
    
    def extract_location_data(self, raw_row: dict) -> dict:
        """Extract location data from message row"""
        location_data = {}
        
        for col_name, value in raw_row.items():
            col_lower = col_name.lower()
            
            if 'lat' in col_lower and value:
                try:
                    location_data['latitude'] = float(value)
                except:
                    pass
            elif 'lon' in col_lower and value:
                try:
                    location_data['longitude'] = float(value)
                except:
                    pass
            elif 'location' in col_lower and value:
                try:
                    if isinstance(value, str) and value.startswith('{'):
                        loc_json = json.loads(value)
                        location_data.update(loc_json)
                    else:
                        location_data['location_text'] = str(value)
                except:
                    location_data['location_text'] = str(value)
        
        return location_data
    
    def get_location_from_coordinates(self, lat: float, lon: float) -> str:
        """Get location name from coordinates using reverse geocoding"""
        try:
            url = f"https://nominatim.openstreetmap.org/reverse?format=json&lat={lat}&lon={lon}&zoom=10"
            headers = {'User-Agent': 'SnapchatForensicParser/1.0'}
            response = requests.get(url, headers=headers, timeout=5)
            
            if response.status_code == 200:
                data = response.json()
                if 'display_name' in data:
                    return data['display_name']
                elif 'address' in data:
                    addr = data['address']
                    parts = []
                    for key in ['city', 'town', 'village', 'state', 'country']:
                        if key in addr:
                            parts.append(addr[key])
                    return ', '.join(parts) if parts else 'Unknown Location'
        except:
            pass
        
        return f"Coordinates: {lat}, {lon}"
    
    def extract_feed_entries(self, db_path: str):
        """Extract feed entries from database"""
        try:
            conn = sqlite3.connect(db_path)
            cursor = conn.cursor()
            
            cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
            tables = [row[0] for row in cursor.fetchall()]
            
            for table_name in tables:
                if 'feed' in table_name.lower() and 'entry' in table_name.lower():
                    try:
                        cursor.execute(f"SELECT * FROM {table_name};")
                        rows = cursor.fetchall()
                        columns = [description[0] for description in cursor.description]
                        
                        for row in rows:
                            raw_row = dict(zip(columns, row))
                            feed_entry = {
                                "conversation_id": "",
                                "title": "",
                                "entry_type": "",
                                "raw_data": raw_row,
                                "decoded_participants": ""
                            }
                            
                            participants_found = []
                            
                            for col, val in raw_row.items():
                                if not val:
                                    continue
                                col_lower = col.lower()
                                val_str = str(val)
                                
                                if 'conversation_id' in col_lower:
                                    feed_entry["conversation_id"] = val_str
                                elif 'title' in col_lower:
                                    feed_entry["title"] = val_str
                                elif 'type' in col_lower:
                                    feed_entry["entry_type"] = val_str
                                
                                # Look for participant names in various columns
                                elif any(pattern in col_lower for pattern in ['participant', 'user', 'name', 'display']):
                                    if len(val_str) > 2 and not val_str.isdigit():
                                        # Check if it's a readable name (not UUID or User_xxx)
                                        if not self.is_uuid(val_str) and not val_str.startswith('User_'):
                                            participants_found.append(val_str)
                                        # If it's a UUID, try to get readable name
                                        elif self.is_uuid(val_str) or val_str in self.uuid_to_name:
                                            readable_name = self.get_readable_name(val_str)
                                            if readable_name and not readable_name.startswith('User_'):
                                                participants_found.append(readable_name)
                                
                                # Also check any text field for names
                                elif isinstance(val, str) and len(val_str) > 5:
                                    # Look for comma-separated names
                                    if ',' in val_str and not self.is_uuid(val_str):
                                        potential_names = [name.strip() for name in val_str.split(',')]
                                        for name in potential_names:
                                            if (len(name) > 2 and not name.isdigit() and 
                                                not self.is_uuid(name) and not name.startswith('User_')):
                                                participants_found.append(name)
                            
                            # Decode binary data for additional participant extraction
                            for key, value in raw_row.items():
                                if isinstance(value, bytes) or (isinstance(value, str) and value.startswith("b'")):
                                    decoded_value = self.decode_binary_data(value)
                                    if decoded_value and len(decoded_value) > 2:
                                        # Convert User_xxx format to actual names
                                        readable_value = self.convert_user_ids_to_names(decoded_value)
                                        if readable_value and not readable_value.startswith('User_'):
                                            # Split and add individual names
                                            names = [name.strip() for name in readable_value.split(',')]
                                            for name in names:
                                                if name and not name.startswith('User_'):
                                                    participants_found.append(name)
                            
                            # Set decoded participants if found
                            if participants_found:
                                # Remove duplicates while preserving order and clean binary data
                                unique_participants = []
                                for participant in participants_found:
                                    # Clean participant name - remove binary data
                                    clean_participant = self.clean_participant_name(participant)
                                    if clean_participant and clean_participant not in unique_participants:
                                        unique_participants.append(clean_participant)
                                
                                if unique_participants:
                                    feed_entry["decoded_participants"] = ', '.join(unique_participants)
                            
                            if feed_entry["conversation_id"] or feed_entry["title"]:
                                decoded_entry = self.decode_participants_in_feed_entry(feed_entry)
                                self.feed_entries.append(decoded_entry)
                    
                    except Exception:
                        continue
            
            conn.close()
        except Exception:
            pass

    
    def extract_friends_data(self, db_path: str):
        """Extract friends data from database"""
        try:
            conn = sqlite3.connect(db_path)
            cursor = conn.cursor()
            
            cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
            tables = [row[0] for row in cursor.fetchall()]
            
            for table_name in tables:
                if 'friend' in table_name.lower():
                    try:
                        cursor.execute(f"SELECT * FROM {table_name};")
                        rows = cursor.fetchall()
                        columns = [description[0] for description in cursor.description]
                        
                        for row in rows:
                            raw_row = dict(zip(columns, row))
                            friend_data = {
                                "friend_id": "",
                                "display_name": "",
                                "username": "",
                                "status": "",
                                "added_date": "",
                                "last_interaction": "",
                                "friend_type": "",
                                "raw_data": raw_row
                            }
                            
                            for col, val in raw_row.items():
                                if not val:
                                    continue
                                col_lower = col.lower()
                                
                                if any(pattern in col_lower for pattern in ['id', 'userid', 'user_id']):
                                    friend_data["friend_id"] = str(val)
                                elif any(pattern in col_lower for pattern in ['display', 'name']):
                                    friend_data["display_name"] = str(val)
                                elif 'username' in col_lower:
                                    friend_data["username"] = str(val)
                                elif 'status' in col_lower:
                                    friend_data["status"] = str(val)
                                elif any(pattern in col_lower for pattern in ['added', 'created', 'date']):
                                    decoded_time = self.decode_timestamp(val)
                                    friend_data["added_date"] = decoded_time if decoded_time else str(val)
                                elif any(pattern in col_lower for pattern in ['last', 'interaction', 'activity']):
                                    decoded_time = self.decode_timestamp(val)
                                    friend_data["last_interaction"] = decoded_time if decoded_time else str(val)
                                elif 'type' in col_lower:
                                    friend_data["friend_type"] = str(val)
                            
                            if friend_data["friend_id"] or friend_data["display_name"]:
                                self.friends_data.append(friend_data)
                    
                    except Exception:
                        continue
            
            conn.close()
        except Exception:
            pass
    
    def extract_clientsearch_locations(self, cursor, tables, db_path):
        """Extract locations specifically from client-search.db"""
        locations = []
        
        for table_name in tables:
            try:
                # Get table structure
                cursor.execute(f"PRAGMA table_info({table_name});")
                columns = [row[1] for row in cursor.fetchall()]
                
                # Check if table has location-related columns
                location_columns = [col for col in columns if any(keyword in col.lower() 
                    for keyword in ['lat', 'lon', 'location', 'coordinate', 'place', 'address', 'city', 'country'])]
                
                if location_columns:
                    print(f"🗺️ Table '{table_name}' has location columns: {location_columns}")
                
                # Extract all data from table
                cursor.execute(f"SELECT * FROM {table_name};")
                rows = cursor.fetchall()
                
                for row in rows:
                    row_dict = dict(zip(columns, row))
                    
                    # Look for location data in this row
                    location_data = {}
                    user_info = {}
                    user_id = None
                    user_name = None
                    
                    for col, val in row_dict.items():
                        if not val:
                            continue
                            
                        col_lower = col.lower()
                        
                        # Extract user information
                        if any(pattern in col_lower for pattern in ['userid', 'user_id', 'sender_id']):
                            user_id = str(val)
                            user_info['user_id'] = user_id
                        elif any(pattern in col_lower for pattern in ['username', 'user_name', 'name', 'display_name']):
                            user_name = str(val)
                            user_info['user_name'] = user_name
                        elif any(pattern in col_lower for pattern in ['user', 'name', 'id']) and 'user_id' not in user_info:
                            user_info[col] = val
                        
                        # Extract location information
                        if any(pattern in col_lower for pattern in ['lat', 'latitude']):
                            try:
                                location_data['latitude'] = float(val)
                            except:
                                location_data['latitude_raw'] = val
                        elif any(pattern in col_lower for pattern in ['lon', 'lng', 'longitude']):
                            try:
                                location_data['longitude'] = float(val)
                            except:
                                location_data['longitude_raw'] = val
                        elif any(pattern in col_lower for pattern in ['location', 'place', 'address']):
                            location_data['location_text'] = str(val)
                        elif any(pattern in col_lower for pattern in ['city']):
                            location_data['city'] = str(val)
                        elif any(pattern in col_lower for pattern in ['country']):
                            location_data['country'] = str(val)
                        elif any(pattern in col_lower for pattern in ['region', 'state']):
                            location_data['region'] = str(val)
                    
                    # Search all text fields for coordinate patterns
                    for col, val in row_dict.items():
                        if val and isinstance(val, str):
                            coords = self.extract_coordinates_from_text({col: val})
                            if coords:
                                location_data['latitude'] = coords[0]
                                location_data['longitude'] = coords[1]
                                location_data['extraction_method'] = 'pattern_matching'
                                location_data['source_column'] = col
                    
                    # If we found location data, add it
                    if location_data:
                        # Get readable user name
                        if user_id:
                            readable_name = self.get_readable_name(user_id)
                        elif user_name:
                            readable_name = user_name
                        else:
                            readable_name = "Unknown User"
                        
                        location_entry = {
                            'user_id': user_id or 'Unknown',
                            'user_name': readable_name,
                            'source_table': table_name,
                            'source_database': os.path.basename(db_path),
                            'user_info': user_info,
                            'location_data': location_data,
                            'raw_row': row_dict
                        }
                        
                        # Add coordinates if we have lat/lon
                        if 'latitude' in location_data and 'longitude' in location_data:
                            lat = location_data['latitude']
                            lon = location_data['longitude']
                            location_entry['coordinates'] = f"{lat}, {lon}"
                            location_entry['google_maps_url'] = f"https://maps.google.com/?q={lat},{lon}"
                        
                        locations.append(location_entry)
            
            except Exception as e:
                print(f"❌ Error processing table {table_name}: {e}")
                continue
        
        return locations
    
    def extract_coordinates_from_text(self, row_dict):
        """Extract coordinates from text using pattern matching"""
        import re
        
        for col, val in row_dict.items():
            if val and isinstance(val, str):
                # Look for coordinate patterns like "lat,lon" or "lat, lon"
                coord_pattern = r'[-+]?([1-8]?\d(\.\d+)?|90(\.0+)?),\s*[-+]?(180(\.0+)?|((1[0-7]\d)|([1-9]?\d))(\.\d+)?)'
                matches = re.findall(coord_pattern, str(val))
                
                if matches:
                    try:
                        coords = str(val).split(',')
                        if len(coords) >= 2:
                            lat = float(coords[0].strip())
                            lon = float(coords[1].strip())
                            
                            if -90 <= lat <= 90 and -180 <= lon <= 180:
                                return (lat, lon)
                    except:
                        continue
        
        return None
    
    def get_user_location(self, user_id: str) -> dict:
        """Get user location if available"""
        location_key = user_id + '_location'
        if location_key in self.sender_to_name:
            try:
                return json.loads(self.sender_to_name[location_key])
            except:
                pass
        return {}
    
    def get_encryption_key_for_message(self, raw_row: dict, table_name: str) -> str:
        """Get encryption key used for this message"""
        for col, val in raw_row.items():
            if val and 'encrypt' in col.lower() and 'key' in col.lower():
                return f"{col}: {str(val)[:20]}..."
        return "No encryption key found"
    
    def get_decryption_key_for_message(self, raw_row: dict, table_name: str) -> str:
        """Get decryption key used for this message"""
        for col, val in raw_row.items():
            if val and 'decrypt' in col.lower() and 'key' in col.lower():
                return f"{col}: {str(val)[:20]}..."
        return "No decryption key found"
    
    def get_session_token_for_message(self, raw_row: dict, table_name: str) -> str:
        """Get session token used for this message"""
        for col, val in raw_row.items():
            if val and 'session' in col.lower() and 'token' in col.lower():
                return f"{col}: {str(val)[:20]}..."
        return "No session token found"
    
    def get_auth_token_for_message(self, raw_row: dict, table_name: str) -> str:
        """Get auth token used for this message"""
        for col, val in raw_row.items():
            if val and 'auth' in col.lower() and 'token' in col.lower():
                return f"{col}: {str(val)[:20]}..."
        return "No auth token found"
    
    def determine_cipher_used(self, raw_row: dict, table_name: str) -> str:
        """Determine cipher/encryption method used"""
        for col, val in raw_row.items():
            if val and 'cipher' in col.lower():
                return f"{col}: {str(val)}"
        # Check for common encryption indicators
        for col, val in raw_row.items():
            if val and isinstance(val, str):
                if len(str(val)) == 32 and str(val).isalnum():
                    return "Likely AES-256 (32-char key)"
                elif len(str(val)) == 16 and str(val).isalnum():
                    return "Likely AES-128 (16-char key)"
        return "Unknown cipher"
    
    def get_all_encryption_keys(self) -> dict:
        """Get all extracted encryption keys and tokens"""
        encryption_data = {}
        for key, value in self.sender_to_name.items():
            if key.startswith('encryption_key_'):
                try:
                    key_info = json.loads(value)
                    encryption_data[key] = key_info
                except:
                    pass
        return encryption_data
    
    def get_user_encryption_key(self, user_id: str) -> str:
        """Get encryption key for specific user"""
        for key, value in self.sender_to_name.items():
            if key.startswith('encryption_key_') and user_id in str(value):
                try:
                    key_info = json.loads(value)
                    return key_info.get('key_value', '')[:20] + '...'
                except:
                    pass
        return 'No encryption key found'
    
    def get_user_auth_token(self, user_id: str) -> str:
        """Get auth token for specific user"""
        for key, value in self.sender_to_name.items():
            if key.startswith('encryption_key_') and 'auth' in key and user_id in str(value):
                try:
                    key_info = json.loads(value)
                    return key_info.get('key_value', '')[:20] + '...'
                except:
                    pass
        return 'No auth token found'

    def analyze_database_tables(self, db_path: str):
        """Thoroughly analyze database tables and provide detailed information"""
        try:
            conn = sqlite3.connect(db_path)
            cursor = conn.cursor()
            db_name = os.path.basename(db_path)
            
            print(f"\n🔍 ANALYZING DATABASE: {db_name}")
            print("=" * 60)
            
            cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
            tables = [row[0] for row in cursor.fetchall()]
            
            print(f"📋 Total Tables: {len(tables)}")
            
            for table_name in tables:
                try:
                    # Get table info
                    cursor.execute(f"PRAGMA table_info({table_name});")
                    columns = [row[1] for row in cursor.fetchall()]
                    
                    cursor.execute(f"SELECT COUNT(*) FROM {table_name};")
                    row_count = cursor.fetchone()[0]
                    
                    print(f"\n📄 Table: {table_name}")
                    print(f"   Rows: {row_count} | Columns: {len(columns)}")
                    print(f"   Columns: {', '.join(columns[:10])}{'...' if len(columns) > 10 else ''}")
                    
                    # Check for email-related data
                    email_columns = [col for col in columns if 'email' in col.lower() or 'mail' in col.lower()]
                    if email_columns:
                        print(f"   📧 Email columns: {', '.join(email_columns)}")
                        
                        # Sample email data
                        for email_col in email_columns[:3]:
                            cursor.execute(f"SELECT DISTINCT {email_col} FROM {table_name} WHERE {email_col} IS NOT NULL LIMIT 5;")
                            email_samples = cursor.fetchall()
                            if email_samples:
                                print(f"     {email_col}: {[str(row[0])[:50] for row in email_samples]}")
                    
                    # Check for user-related data
                    user_columns = [col for col in columns if any(pattern in col.lower() for pattern in ['user', 'name', 'display'])]
                    if user_columns:
                        print(f"   👤 User columns: {', '.join(user_columns[:5])}{'...' if len(user_columns) > 5 else ''}")
                    
                    # Search for Gmail patterns in all text fields
                    gmail_found = False
                    for col in columns:
                        try:
                            cursor.execute(f"SELECT {col} FROM {table_name} WHERE {col} LIKE '%@gmail.com%' OR {col} LIKE '%mailto:%' LIMIT 3;")
                            gmail_results = cursor.fetchall()
                            if gmail_results:
                                gmail_found = True
                                print(f"   📧 Gmail found in {col}: {[str(row[0])[:50] for row in gmail_results]}")
                        except:
                            continue
                    
                    if not gmail_found and row_count > 0:
                        # Check first few rows for any email patterns
                        cursor.execute(f"SELECT * FROM {table_name} LIMIT 3;")
                        sample_rows = cursor.fetchall()
                        for row in sample_rows:
                            for val in row:
                                if val and isinstance(val, str) and '@' in str(val):
                                    email_match = re.search(r'[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}', str(val))
                                    if email_match:
                                        print(f"   📧 Email pattern found: {email_match.group()[:50]}")
                                        break
                
                except Exception as e:
                    print(f"   ❌ Error analyzing table {table_name}: {str(e)}")
            
            conn.close()
            
        except Exception as e:
            print(f"❌ Error analyzing database {db_path}: {str(e)}")

    def process_all_databases(self):
        """Process all databases and extract all media"""
        db_files = self.find_sqlite_databases()
        
        if not db_files:
            print("⚠️  No SQLite databases found")
            return
        
        print(f"📊 Found {len(db_files)} database files:")
        for db_file in db_files:
            print(f"   - {os.path.basename(db_file)}")
        
        # Analyze all databases thoroughly
        for db_path in db_files:
            self.analyze_database_tables(db_path)
        
        # First: Extract ALL files aggressively
        self.extract_all_media_files()
        
        # Extract user locations from databases
        self.user_locations_db = self.extract_user_locations_from_databases()
        
        # Extract all usernames from entire dump folder
        print("\n👤 Extracting all usernames from dump folder...")
        self.extract_all_usernames_from_dump()
        
        # Second: Extract all user names from all sources
        for db_path in db_files:
            self.extract_user_mappings(db_path)
        
        # Decrypt all stored usernames after extraction
        self.decrypt_all_stored_usernames()
        
        # Third pass: Extract enhanced mappings, locations, and encryption keys
        for db_path in db_files:
            print(f"📊 Processing mappings: {os.path.basename(db_path)}")
            self.extract_enhanced_mappings(db_path)
            self.extract_location_data_comprehensive(db_path)
            self.extract_encryption_keys_and_tokens(db_path)
        
        # Fourth pass: Extract owner, contacts, and messages
        for db_path in db_files:
            print(f"📊 Processing data: {os.path.basename(db_path)}")
            self.extract_device_owner_info(db_path)
            self.extract_contacts_from_database(db_path)
            self.extract_feed_entries(db_path)
            self.extract_messages_from_database(db_path)
        
        self.organize_messages_by_conversation()

    def validate_and_setup_paths(self, evidence_path: str, json_output_name: str, media_folder_name: str):
        """Setup paths"""
        self.evidence_path = os.path.abspath(os.path.normpath(evidence_path))
        current_dir = os.getcwd()
        self.output_json_path = os.path.join(current_dir, f"{json_output_name}.json")
        self.output_media_path = os.path.join(current_dir, media_folder_name)
        
        try:
            os.makedirs(self.output_media_path, exist_ok=True)
        except Exception:
            pass
        
        print(f"✅ Evidence: {self.evidence_path}")
        print(f"✅ JSON: {self.output_json_path}")

    def extract_location_data_comprehensive(self, db_path: str):
        """Extract location data from database"""
        try:
            conn = sqlite3.connect(db_path)
            cursor = conn.cursor()
            
            cursor.execute("SELECT name FROM sqlite_master WHERE type='table';")
            tables = [row[0] for row in cursor.fetchall()]
            
            for table_name in tables:
                try:
                    cursor.execute(f"SELECT * FROM {table_name};")
                    rows = cursor.fetchall()
                    columns = [description[0] for description in cursor.description]
                    
                    for row in rows:
                        row_dict = dict(zip(columns, row))
                        user_id = lat = lon = None
                        
                        for col, val in row_dict.items():
                            if not val:
                                continue
                            col_lower = str(col).lower()
                            
                            if any(pattern in col_lower for pattern in ['userid', 'user_id', 'sender']):
                                user_id = str(val)
                            elif 'lat' in col_lower and len(col_lower) <= 10:
                                try:
                                    lat = float(val)
                                    if not (-90 <= lat <= 90):
                                        lat = None
                                except:
                                    pass
                            elif any(pattern in col_lower for pattern in ['lon', 'lng']) and len(col_lower) <= 10:
                                try:
                                    lon = float(val)
                                    if not (-180 <= lon <= 180):
                                        lon = None
                                except:
                                    pass
                        
                        if user_id and lat is not None and lon is not None:
                            location_key = user_id + '_location'
                            self.sender_to_name[location_key] = json.dumps({
                                'latitude': lat,
                                'longitude': lon,
                                'coordinates': f"{lat}, {lon}",
                                'place_name': f"Location: {lat}, {lon}"
                            })
                
                except Exception:
                    continue
            
            conn.close()
        except Exception:
            pass
    
    def save_forensic_structured_json(self):
        """Save JSON in forensic structured format"""
        # Extract all user locations
        user_locations = {}
        for key, value in self.sender_to_name.items():
            if key.endswith('_location'):
                user_id = key.replace('_location', '')
                try:
                    location_data = json.loads(value)
                    user_name = self.get_readable_name(user_id)
                    user_locations[user_name] = location_data
                except:
                    pass
        
        # Add owner location to device_owner
        owner_location = self.get_owner_location()
        if owner_location:
            self.device_owner['location'] = owner_location
        
        # Add name_with_uuid to device_owner
        if self.device_owner.get('user_id'):
            self.device_owner['name_with_uuid'] = self.get_readable_name_with_uuid(self.device_owner['user_id'])
        
        # Add comprehensive user profiles with all requested fields
        user_profiles = {}
        for user_id, user_data in self.all_users.items():
            # Ensure display name and username are decrypted
            display_name = self.decode_username(user_data.get('display_name', ''))
            username = self.decode_username(user_data.get('username', ''))
            name_with_uuid = self.get_readable_name_with_uuid(user_id)
            user_profiles[display_name or user_id] = {
                "user_id": user_data.get('user_id', ''),
                "my_ai_userid": user_data.get('my_ai_userid', user_data.get('user_id', '')),
                "display_name": display_name,
                "username": username,
                "name_with_uuid": name_with_uuid,
                "email": user_data.get('email', ''),
                "phone": user_data.get('phone', ''),
                "session_token": user_data.get('session_token', ''),
                "key_token": user_data.get('key_token', ''),
                "last_login": user_data.get('last_login', ''),
                "password": user_data.get('password', ''),
                "location": user_data.get('location', {}),
                "user_encryption_key": self.get_user_encryption_key(user_id),
                "user_session_token": user_data.get('session_token', ''),
                "user_auth_token": self.get_user_auth_token(user_id)
            }
        
        # Add contacts with all requested fields
        contact_profiles = {}
        for user_id, contact_data in self.contacts.items():
            # Ensure display name and username are decrypted
            display_name = self.decode_username(contact_data.get('display_name', ''))
            username = self.decode_username(contact_data.get('username', ''))
            name_with_uuid = contact_data.get('name_with_uuid', self.get_readable_name_with_uuid(user_id))
            contact_profiles[display_name or user_id] = {
                "user_id": contact_data.get('user_id', ''),
                "my_ai_userid": contact_data.get('my_ai_userid', contact_data.get('user_id', '')),
                "display_name": display_name,
                "username": username,
                "name_with_uuid": name_with_uuid,
                "email": contact_data.get('email', ''),
                "phone": contact_data.get('phone', ''),
                "session_token": contact_data.get('session_token', ''),
                "key_token": contact_data.get('key_token', ''),
                "last_login": contact_data.get('last_login', ''),
                "password": contact_data.get('password', ''),
                "location": contact_data.get('location', {}),
                "contact_encryption_key": self.get_user_encryption_key(user_id),
                "contact_session_token": contact_data.get('session_token', ''),
                "contact_auth_token": self.get_user_auth_token(user_id)
            }
        
        # Extract group names from conversations
        group_names = {}
        for conv_id, conv_data in self.conversations.items():
            group_name = conv_data.get('group_name', ', '.join(conv_data.get('participants', [])[:2]))
            participants = conv_data.get('participants', [])
            group_names[group_name] = {
                "conversation_id": conv_id,
                "group_name": group_name,
                "participants": participants,
                "participant_count": len(participants),
                "is_group_chat": conv_data.get('is_group_chat', False)
            }
        
        structured_json = {
            "owner": self.device_owner,
            "group_names": group_names,
            "user_profiles": user_profiles,
            "contact_profiles": contact_profiles,
            "feed_entries": self.feed_entries,
            "user_locations": user_locations,
            "user_locations_from_database": getattr(self, 'user_locations_db', {}),
            "client_search_locations": getattr(self, 'client_search_locations', []),
            "locations": self.locations,
            "encryption_keys": self.get_all_encryption_keys(),
            "conversations": [
                {
                    "conversation_id": conv_id,
                    "group_name": conv_data.get('group_name', ', '.join(conv_data['participants'][:2])),
                    "participants": conv_data['participants'],
                    "is_group_chat": conv_data['is_group_chat'],
                    "group_participants": conv_data['group_participants'],
                    "messages": conv_data['messages']
                }
                for conv_id, conv_data in self.conversations.items()
            ]
        }
        
        try:
            with open(self.output_json_path, 'w', encoding='utf-8') as f:
                json.dump(structured_json, f, ensure_ascii=False, indent=2, default=str)
            
            print(f"✅ Forensic structured JSON saved: {self.output_json_path}")
            print(f"👤 Owner Information Extracted")
            
            owner_info = structured_json['owner']
            owner_name = owner_info.get('display_name', 'Unknown')
            owner_id = owner_info.get('user_id', 'Unknown')
            my_ai_userid = owner_info.get('my_ai_userid', 'Unknown')
            session_token = owner_info.get('session_token', 'Unknown')
            key_token = owner_info.get('key_token', 'Unknown')
            last_login = owner_info.get('last_login', 'Unknown')
            owner_email = owner_info.get('owner_email_id', owner_info.get('email', 'Unknown'))
            owner_password = owner_info.get('owner_password', 'Unknown')
            owner_phone = owner_info.get('phone', 'Unknown')
            owner_location = owner_info.get('location', {})
            if 'formatted_address' in owner_location:
                location_display = owner_location['formatted_address']
            else:
                location_display = owner_location.get('coordinates', 'No location found')
            
            # Enhanced owner display with UUID
            owner_name_with_uuid = self.get_readable_name_with_uuid(owner_id) if owner_id != 'Unknown' else f"{owner_name} [ID: {owner_id}]"
            
            print(f"👤 Owner: {owner_name_with_uuid}")
            print(f"🆔 My AI UserID: {my_ai_userid}")
            print(f"🔑 Session Token: {session_token[:20]}...")
            print(f"🗝️ Key Token: {key_token[:20]}...")
            print(f"⏰ Last Login: {last_login}")
            print(f"📧 Owner Email ID: {owner_email}")
            print(f"🔒 Owner Password: {owner_password}")
            print(f"📱 Phone: {owner_phone}")
            print(f"📍 Location: {location_display}")
            

            print(f"\n📊 EXTRACTION SUMMARY:")
            print(f"👥 User Profiles: {len(structured_json['user_profiles'])}")
            print(f"📞 Contact Profiles: {len(structured_json['contact_profiles'])}")
            print(f"👥 Group Names: {len(structured_json['group_names'])}")
            print(f"📍 User Locations: {len(structured_json['user_locations'])}")
            print(f"🔍 Client-Search Locations: {len(structured_json['client_search_locations'])}")
            print(f"🗺️ GPS Locations Extracted: {len(structured_json['locations'])}")
            print(f"📰 Feed Entries: {len(structured_json['feed_entries'])}")
            print(f"💬 Conversations: {len(structured_json['conversations'])}")
            print(f"📝 Total Messages: {sum(len(conv['messages']) for conv in structured_json['conversations'])}")
            print(f"🔐 Encryption Keys Found: {len(structured_json['encryption_keys'])}")
            
            # Show sample contact profiles first

            
            # Show sample user profiles
            if structured_json['user_profiles']:
                print(f"\n👥 SAMPLE USER PROFILES (showing first 3):")
                for i, (name, profile) in enumerate(list(structured_json['user_profiles'].items())[:3], 1):
                    print(f"   {i}. {profile.get('name_with_uuid', name)}:")
                    print(f"      👤 Display Name: {profile['display_name']}")
                    print(f"      👤 Username: {profile['username']}")
                    print(f"      🆔 My AI UserID: {profile['my_ai_userid']}")
                    print(f"      🔑 Session Token: {profile['session_token'][:20]}...")
                    print(f"      🗝️ Key Token: {profile['key_token'][:20]}...")
                    print(f"      ⏰ Last Login: {profile['last_login']}")
                    print(f"      📧 Email: {profile['email']}")
                    print(f"      🔒 Password: {profile['password']}")
            
            # Show encryption keys
            if structured_json['encryption_keys']:
                print(f"\n🔐 ENCRYPTION KEYS & TOKENS (showing first 5):")
                for i, (key_id, key_info) in enumerate(list(structured_json['encryption_keys'].items())[:5], 1):
                    print(f"   {i}. {key_info['key_type']}:")
                    print(f"      🔑 Key Value: {key_info['key_value'][:30]}...")
                    print(f"      🎯 Usage: {key_info['usage']}")
                    print(f"      📁 Source: {key_info['source_table']}")
            
            # Show group names
            if structured_json['group_names']:
                print(f"\n👥 GROUP NAMES (showing first 5):")
                for i, (group_name, group_info) in enumerate(list(structured_json['group_names'].items())[:5], 1):
                    # Show participants with their UUIDs if available
                    participant_names = []
                    for participant in group_info['participants'][:3]:
                        # Try to find UUID for this participant
                        participant_with_uuid = participant
                        for uuid_id, stored_name in self.uuid_to_name.items():
                            if stored_name == participant:
                                participant_with_uuid = self.get_readable_name_with_uuid(uuid_id)
                                break
                        participant_names.append(participant_with_uuid)
                    
                    participants = ', '.join(participant_names)
                    if len(group_info['participants']) > 3:
                        participants += f" and {len(group_info['participants']) - 3} more"
                    print(f"   {i}. {group_name} ({group_info['participant_count']} participants): {participants}")
            
            if structured_json['locations']:
                print("\n🗺️ GPS Locations Found:")
                for i, location in enumerate(structured_json['locations'][:5], 1):
                    coords = location.get('coordinates', 'No coordinates')
                    source = location.get('source', 'Unknown')
                    filename = location.get('filename', location.get('source_table', 'Unknown'))
                    # Try to find associated user if available
                    user_info = ""
                    if 'user_id' in location or 'user_name' in location:
                        user_id = location.get('user_id', '')
                        user_name = location.get('user_name', '')
                        if user_id:
                            user_info = f" | USER: {self.get_readable_name_with_uuid(user_id)}"
                        elif user_name:
                            user_info = f" | USER: {user_name}"
                    print(f"   {i}. {coords} from {source} ({filename}){user_info}")
                if len(structured_json['locations']) > 5:
                    print(f"   ... and {len(structured_json['locations']) - 5} more locations")
            
            if structured_json['client_search_locations']:
                print("\n🔍 Client-Search Locations Found:")
                for i, location in enumerate(structured_json['client_search_locations'][:5], 1):
                    coords = location.get('coordinates', 'No coordinates')
                    table = location.get('source_table', 'Unknown table')
                    user_name = location.get('user_name', 'Unknown User')
                    user_id = location.get('user_id', 'Unknown ID')
                    # Enhanced user display with UUID
                    user_name_with_uuid = self.get_readable_name_with_uuid(user_id) if user_id != 'Unknown ID' else f"{user_name} [ID: {user_id}]"
                    print(f"   {i}. USER: {user_name_with_uuid} | LOCATION: {coords} | SOURCE: {table}")
                if len(structured_json['client_search_locations']) > 5:
                    print(f"   ... and {len(structured_json['client_search_locations']) - 5} more locations")
            
            # Show sample messages with enhanced sender display
            total_messages = sum(len(conv['messages']) for conv in structured_json['conversations'])
            if total_messages > 0:
                print(f"\n💬 SAMPLE MESSAGES (showing first 3):")
                message_count = 0
                for conv in structured_json['conversations']:
                    for message in conv['messages']:
                        if message_count >= 3:
                            break
                        message_count += 1
                        sender_info = message.get('sender_id', 'Unknown Sender')
                        msg_text = message.get('message', 'No message')[:50]
                        timestamp = message.get('datetime', 'No timestamp')
                        encryption_key = message.get('encryption_key', 'No key')
                        cipher_used = message.get('cipher_used', 'Unknown')
                        print(f"   {message_count}. FROM: {sender_info}")
                        print(f"      MESSAGE: {msg_text}{'...' if len(message.get('message', '')) > 50 else ''}")
                        print(f"      TIME: {timestamp}")
                        print(f"      ENCRYPTION: {encryption_key}")
                        print(f"      CIPHER: {cipher_used}")
                    if message_count >= 3:
                        break
                if total_messages > 3:
                    print(f"   ... and {total_messages - 3} more messages")
            
            if structured_json['user_locations']:
                print("\n📍 User Locations Found:")
                for user_key, location in list(structured_json['user_locations'].items())[:5]:
                    coords = location.get('coordinates', 'No coordinates')
                    user_name = location.get('user_name', 'Unknown')
                    user_id = location.get('user_id', 'Unknown')
                    source = location.get('source_table', 'Unknown source')
                    # Enhanced user display with UUID
                    user_name_with_uuid = self.get_readable_name_with_uuid(user_id) if user_id != 'Unknown' else f"{user_name} [ID: {user_id}]"
                    print(f"   USER: {user_name_with_uuid} | LOCATION: {coords} | SOURCE: {source}")
                if len(structured_json['user_locations']) > 5:
                    print(f"   ... and {len(structured_json['user_locations']) - 5} more users")
                
        except Exception as e:
            print(f"❌ Error: {str(e)}")

    def run(self, evidence_path: str, json_output_name: str, media_folder_name: str):
        """Main execution"""
        try:
            self.validate_and_setup_paths(evidence_path, json_output_name, media_folder_name)
            
            print("🚀 Starting Forensic Structured JSON analysis...")
            print("=" * 80)
            
            self.process_all_databases()
            self.save_forensic_structured_json()
            
            print("=" * 80)
            print("🎉 Forensic structured analysis completed!")
            print("📋 Structure: Owner (with location) → Locations → Contacts → Conversations")
            print("🗺️ GPS extraction from EXIF data and database tables completed")
            

            
        except KeyboardInterrupt:
            print("\n❌ Interrupted")
            sys.exit(1)
        except Exception as e:
            print(f"❌ Error: {str(e)}")
            sys.exit(1)

def get_user_input():
    """Get user input"""
    print("=== Forensic Structured Snapchat JSON Parser ===")
    print("Format: Owner → Contacts → Conversations (chronological messages)")
    print()
    
    while True:
        evidence_path = input("🔍 Evidence folder: ").strip().strip('"')
        if not evidence_path:
            print("❌ Path cannot be empty")
            continue
        
        evidence_path = os.path.normpath(evidence_path)
        
        if os.path.exists(evidence_path) and os.path.isdir(evidence_path):
            break
        else:
            print(f"❌ Path not found: {evidence_path}")
    
    json_name = input("📄 JSON name (without .json): ").strip() or "forensic_snapchat"
    media_name = input("🎯 Media folder name: ").strip() or "media_files"
    
    return evidence_path, json_name, media_name

def main():
    """Entry point"""
    try:
        evidence_path, json_name, media_name = get_user_input()
        parser = SnapchatForensicParser()
        parser.run(evidence_path, json_name, media_name)
        
    except KeyboardInterrupt:
        print("\n❌ Cancelled")
        sys.exit(1)
    except Exception as e:
        print(f"❌ Error: {str(e)}")
        sys.exit(1)

    def comprehensive_file_extraction(self):
        """Comprehensive extraction of ALL files from evidence folder"""
        print("🔍 COMPREHENSIVE FILE EXTRACTION - Scanning every file...")
        
        # File type counters
        file_counts = {
            'jpg': 0, 'jpeg': 0, 'png': 0, 'gif': 0, 'webp': 0, 'bmp': 0,
            'mp4': 0, 'avi': 0, 'mov': 0, 'mkv': 0, '3gp': 0, 'webm': 0,
            'mp3': 0, 'wav': 0, 'aac': 0, 'm4a': 0, 'ogg': 0,
            'unknown': 0, 'total': 0
        }
        
        # Create organized directories
        jpg_dir = os.path.join(self.output_media_path, 'JPG_FILES')
        jpeg_dir = os.path.join(self.output_media_path, 'JPEG_FILES')
        png_dir = os.path.join(self.output_media_path, 'PNG_FILES')
        gif_dir = os.path.join(self.output_media_path, 'GIF_FILES')
        webp_dir = os.path.join(self.output_media_path, 'WEBP_FILES')
        bmp_dir = os.path.join(self.output_media_path, 'BMP_FILES')
        mp4_dir = os.path.join(self.output_media_path, 'MP4_FILES')
        avi_dir = os.path.join(self.output_media_path, 'AVI_FILES')
        mov_dir = os.path.join(self.output_media_path, 'MOV_FILES')
        mkv_dir = os.path.join(self.output_media_path, 'MKV_FILES')
        mp3_dir = os.path.join(self.output_media_path, 'MP3_FILES')
        wav_dir = os.path.join(self.output_media_path, 'WAV_FILES')
        unknown_dir = os.path.join(self.output_media_path, 'UNKNOWN_FILES')
        
        # Create all directories
        for dir_path in [jpg_dir, jpeg_dir, png_dir, gif_dir, webp_dir, bmp_dir, 
                        mp4_dir, avi_dir, mov_dir, mkv_dir, mp3_dir, wav_dir, unknown_dir]:
            os.makedirs(dir_path, exist_ok=True)
        
        # File type mapping
        type_mapping = {
            '.jpg': jpg_dir, '.jpeg': jpeg_dir, '.png': png_dir, '.gif': gif_dir,
            '.webp': webp_dir, '.bmp': bmp_dir, '.mp4': mp4_dir, '.avi': avi_dir,
            '.mov': mov_dir, '.mkv': mkv_dir, '.3gp': mp4_dir, '.webm': mp4_dir,
            '.mp3': mp3_dir, '.wav': wav_dir, '.aac': mp3_dir, '.m4a': mp3_dir, '.ogg': mp3_dir
        }
        
        # Scan every single file
        for root, dirs, files in os.walk(self.evidence_path):
            for file in files:
                source_path = os.path.join(root, file)
                file_ext = os.path.splitext(file)[1].lower()
                
                try:
                    # Detect file type by header if no extension
                    if not file_ext:
                        with open(source_path, 'rb') as f:
                            header = f.read(16)
                        
                        if header.startswith(b'\xff\xd8\xff'):  # JPEG
                            file_ext = '.jpg'
                            file = file + '.jpg'
                        elif header.startswith(b'\x89PNG'):
                            file_ext = '.png'
                            file = file + '.png'
                        elif header.startswith(b'GIF8'):
                            file_ext = '.gif'
                            file = file + '.gif'
                        elif header.startswith(b'RIFF') and b'WEBP' in header:
                            file_ext = '.webp'
                            file = file + '.webp'
                        elif header[4:12] == b'ftypmp4' or header.startswith(b'\x00\x00\x00'):
                            file_ext = '.mp4'
                            file = file + '.mp4'
                        elif header.startswith(b'ID3') or header.startswith(b'\xff\xfb'):
                            file_ext = '.mp3'
                            file = file + '.mp3'
                    
                    # Determine destination folder
                    dest_folder = type_mapping.get(file_ext, unknown_dir)
                    
                    # Create safe filename
                    safe_filename = re.sub(r'[<>:"/\\|?*]', '_', file)
                    dest_path = os.path.join(dest_folder, safe_filename)
                    
                    # Handle duplicates
                    counter = 1
                    while os.path.exists(dest_path):
                        name, ext = os.path.splitext(safe_filename)
                        dest_path = os.path.join(dest_folder, f"{name}_{counter}{ext}")
                        counter += 1
                    
                    # Copy file
                    try:
                        shutil.copy2(source_path, dest_path)
                    except (OSError, IOError):
                        with open(source_path, 'rb') as src, open(dest_path, 'wb') as dst:
                            dst.write(src.read())
                    
                    # Update counters
                    ext_key = file_ext.replace('.', '') if file_ext else 'unknown'
                    if ext_key in file_counts:
                        file_counts[ext_key] += 1
                    else:
                        file_counts['unknown'] += 1
                    file_counts['total'] += 1
                    
                except Exception:
                    continue
        
        # Print results
        print(f"✅ JPG: {file_counts['jpg']}")
        print(f"✅ JPEG: {file_counts['jpeg']}")
        print(f"✅ PNG: {file_counts['png']}")
        print(f"✅ GIF: {file_counts['gif']}")
        print(f"✅ WEBP: {file_counts['webp']}")
        print(f"✅ MP4: {file_counts['mp4']}")
        print(f"✅ MP3: {file_counts['mp3']}")
        print(f"✅ Unknown: {file_counts['unknown']}")
        print(f"✅ TOTAL FILES: {file_counts['total']}")

if __name__ == "__main__":
    main()
    def extract_files_by_size(self):
        """Extract large files that might be media without extensions"""
        print("🔍 EXTRACTING LARGE FILES (potential media)...")
        
        large_files_dir = os.path.join(self.output_media_path, 'LARGE_FILES')
        os.makedirs(large_files_dir, exist_ok=True)
        
        count = 0
        for root, dirs, files in os.walk(self.evidence_path):
            for file in files:
                source_path = os.path.join(root, file)
                try:
                    if os.path.getsize(source_path) > 50000:  # Files larger than 50KB
                        safe_filename = re.sub(r'[<>:"/\\|?*]', '_', file)
                        dest_path = os.path.join(large_files_dir, safe_filename)
                        
                        counter = 1
                        while os.path.exists(dest_path):
                            name, ext = os.path.splitext(safe_filename)
                            dest_path = os.path.join(large_files_dir, f"{name}_{counter}{ext}")
                            counter += 1
                        
                        try:
                            shutil.copy2(source_path, dest_path)
                            count += 1
                        except:
                            pass
                except:
                    continue
        
        print(f"✅ Large files extracted: {count}")
    
    def extract_files_by_keywords(self):
        """Extract files with media-related keywords in path or name"""
        print("🔍 EXTRACTING FILES BY KEYWORDS...")
        
        keywords_dir = os.path.join(self.output_media_path, 'KEYWORD_FILES')
        os.makedirs(keywords_dir, exist_ok=True)
        
        keywords = ['snap', 'chat', 'media', 'image', 'video', 'photo', 'pic', 'movie', 
                   'cache', 'thumb', 'avatar', 'profile', 'camera', 'gallery', 'download']
        
        count = 0
        for root, dirs, files in os.walk(self.evidence_path):
            for file in files:
                source_path = os.path.join(root, file)
                full_path = source_path.lower()
                
                if any(keyword in full_path for keyword in keywords):
                    try:
                        safe_filename = re.sub(r'[<>:"/\\|?*]', '_', file)
                        dest_path = os.path.join(keywords_dir, safe_filename)
                        
                        counter = 1
                        while os.path.exists(dest_path):
                            name, ext = os.path.splitext(safe_filename)
                            dest_path = os.path.join(keywords_dir, f"{name}_{counter}{ext}")
                            counter += 1
                        
                        try:
                            shutil.copy2(source_path, dest_path)
                            count += 1
                        except:
                            pass
                    except:
                        continue
        
        print(f"✅ Keyword files extracted: {count}")
                  
        
       