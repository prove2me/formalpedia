-- Prove2me | Theorems.hex_40.hex_1a.Thm_AesGcmDebianAll_publicOk_aes_v8_set_encrypt_key
-- name    : AesGcmDebianAll.publicOk_aes_v8_set_encrypt_key
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:07:41.133859+00:00
-- url     : https://prove2.me/theorems/401a4239-2529-5ec3-8e08-6a59b85c333e
-- title:
--   FIPS 197 §5.2 — aes_v8_set_encrypt_key writes KeyExpansion() for 128-, 192- and 256-bit keys, and returns −2 or −1 on a bad bit count or a null pointer
-- statement:
--   Total correctness of the exported function `aes_v8_set_encrypt_key(userKey, bits, key)` (`x0`, `w1`, `x2`) in Debian's AArch64 object code of OpenSSL's `aesv8-armx.pl`, as a conjunction of three contracts, each `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU (for `setKeySpec`, every CPU reporting FP, Advanced SIMD and AES: `onCpu ReqAes`), every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. On a CPU without these features the first contract asserts nothing; the two refusals hold on every CPU, since they return before any AES instruction.
--   - `setKeySpec`, ghost $(ro, uk, ks)$. **Before:** the key bytes $uk$, of length 16, 24 or 32, at `userKey` (owned or read-only), the low 32 bits of `x1` equal to $8|uk|$, both pointers nonzero, 244 owned bytes $ks$ at `key`, and a 16-byte stack frame. **After:** `w0` $= 0$, $uk$ handed back, and at `key` 244 bytes $ks'$ with `KeySchedOk uk ks'`: the first $16(Nr + 1)$ bytes are FIPS 197's expanded key `expandedKey uk` and bytes 240–243 hold $Nr$ (10, 12 or 14) little-endian.
--   - `setKeyBadBitsSpecF 16`. **Before:** both pointers nonzero, the low 32 bits of `x1` none of 128, 192, 256, a 16-byte frame. **After:** `w0` $= -2$ ($\mathtt{0xfffffffe}$); no memory but the frame is owned, so none other is touched.
--   - `setKeyNullSpecF 16`. **Before:** `userKey` or `key` zero, a 16-byte frame. **After:** `w0` $= -1$.
-- source:
--   NIST, Advanced Encryption Standard (AES), FIPS 197, updated May 9, 2023 (https://doi.org/10.6028/NIST.FIPS.197-upd1), §5.2, KeyExpansion() (p. 17), implemented by aes_v8_set_encrypt_key of crypto/aes/asm/aesv8-armx.pl in Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_aes_v8_set_encrypt_key :
    publicOk "aes_v8_set_encrypt_key" (onCpu ReqAes AesGcmDebian.setKeySpec) ∧
    publicOk "aes_v8_set_encrypt_key" (fun _ _ => setKeyBadBitsSpecF 16) ∧
    publicOk "aes_v8_set_encrypt_key" (fun _ _ => setKeyNullSpecF 16) := by
  sorry

end AesGcmDebianAll
