-- Prove2me | Theorems.hex_41.hex_8e.Thm_AesGcmDebianAll_gcm_decrypt_ok
-- name    : AesGcmDebianAll.gcm_decrypt_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:06:57.315369+00:00
-- url     : https://prove2.me/theorems/418ee4c9-a05f-5674-ad1b-d114371bac20
-- title:
--   CRYPTO_gcm128_decrypt decrypts the next piece of a message, for every configuration
-- statement:
--   `CRYPTO_gcm128_decrypt(ctx, in, out, len)` meets `gcmCryptSpec false false 224 gcmRepAll`: as for encryption (224-byte stack frame), writing the input XORed with the key stream at offset $|C|$ to `out` and representing the ciphertext extended by the input bytes. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmAllLib`, and for every CPU, every placement and hook table with `EnvOk`, the placed function meets the contract on the semantics with CPU features (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's read-only data lent to the call (bundle `AesGcmDebianAll_Spec`). The context representation is `gcmRepAll` (bundle `AesGcmDebianAll_GcmRep`), over every configuration `cfg` (AES implementation and GHASH implementation).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_decrypt of the compiled object libcrypto-lib-gcm128.o (Debian OpenSSL 3.5.9, arm64)

import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep

namespace AesGcmDebianAll

theorem gcm_decrypt_ok :
    publicOk "CRYPTO_gcm128_decrypt" (gcmCryptSpec false false 224 gcmRepAll) := by
  sorry

end AesGcmDebianAll
