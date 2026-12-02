-- Prove2me | Theorems.hex_45.hex_a8.Thm_AesGcmDebianAll_publicOk_AES_set_encrypt_key
-- name    : AesGcmDebianAll.publicOk_AES_set_encrypt_key
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:18:33.175824+00:00
-- url     : https://prove2.me/theorems/45a894b4-47e5-5980-bf53-2e6d7bd80d71
-- title:
--   aes_core.c, AES_set_encrypt_key — writes the key schedule in the C code's word layout for 128-, 192- and 256-bit keys, and returns −2 or −1 on a bad bit count or a null pointer
-- statement:
--   Total correctness of the exported function `AES_set_encrypt_key(userKey, bits, key)` (`x0`, `w1`, `x2`) in Debian's AArch64 object code of OpenSSL's `aes_core.c`, as a conjunction of three contracts, each `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU, every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged.
--   - `setKeyCSpec 0`, ghost $(ro, uk, ks)$. **Before:** the key bytes $uk$, of length 16, 24 or 32, at `userKey` (owned or read-only), the low 32 bits of `x1` equal to $8|uk|$, both pointers nonzero, 244 owned bytes $ks$ at `key`; no stack (the code uses none). **After:** `w0` $= 0$, $uk$ handed back, and at `key` 244 bytes $ks'$ with `KeySchedOkC uk ks'`: the first $16(Nr + 1)$ bytes are FIPS 197's expanded key with the bytes of each 4-byte word reversed (`expandedKeyC uk`), and bytes 240–243 hold $Nr$ (10, 12 or 14) little-endian.
--   - `setKeyBadBitsSpecF 0`. **Before:** both pointers nonzero, the low 32 bits of `x1` none of 128, 192, 256. **After:** `w0` $= -2$ ($\mathtt{0xfffffffe}$); no memory but the frame is owned, so none other is touched.
--   - `setKeyNullSpecF 0`. **Before:** `userKey` or `key` zero. **After:** `w0` $= -1$.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/aes/aes_core.c lines 3045–3110 (AES_set_encrypt_key)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_AES_set_encrypt_key :
    publicOk "AES_set_encrypt_key" (fun _ _ => setKeyCSpec 0) ∧
    publicOk "AES_set_encrypt_key" (fun _ _ => setKeyBadBitsSpecF 0) ∧
    publicOk "AES_set_encrypt_key" (fun _ _ => setKeyNullSpecF 0) := by
  sorry

end AesGcmDebianAll
