-- Prove2me | Theorems.hex_04.hex_93.Thm_AesGcmDebian_gcm_setiv_ok
-- name    : AesGcmDebian.gcm_setiv_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T21:13:36.658681+00:00
-- url     : https://prove2.me/theorems/04938d5a-5429-549d-88ca-c352ab33d66f
-- title:
--   CRYPTO_gcm128_setiv starts a message with the given IV
-- statement:
--   `CRYPTO_gcm128_setiv(ctx, iv, len)` meets `gcmSetivSpec gcmRep`: from any represented state, the key schedule of its key and $len$ IV bytes with $8\,len < 2^{64}$ (80-byte stack frame), it returns with the context representing the same key, the IV, empty AAD and no ciphertext. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call (bundle `AesGcmDebian_Spec`). The context representation is `gcmRep` (bundle `AesGcmDebian_GcmRep`).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_setiv of the compiled object libcrypto-lib-gcm128.o

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep

namespace AesGcmDebian

theorem gcm_setiv_ok :
    publicOk "CRYPTO_gcm128_setiv" (gcmSetivSpec gcmRep) := by
  sorry

end AesGcmDebian
