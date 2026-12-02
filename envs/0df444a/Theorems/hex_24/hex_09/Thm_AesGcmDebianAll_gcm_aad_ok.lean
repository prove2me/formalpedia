-- Prove2me | Theorems.hex_24.hex_09.Thm_AesGcmDebianAll_gcm_aad_ok
-- name    : AesGcmDebianAll.gcm_aad_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:06:57.230151+00:00
-- url     : https://prove2.me/theorems/24096327-c4d5-5854-b7b1-c16526b4cbb3
-- title:
--   CRYPTO_gcm128_aad appends additional authenticated data, for every configuration
-- statement:
--   `CRYPTO_gcm128_aad(ctx, aad, len)` meets `gcmAadSpec 64 gcmRepAll`: from a represented state with an IV, AAD $A$ and no ciphertext yet, and $len$ bytes $a$ with $|A| + |a| \le 2^{61}$ (64-byte stack frame), it returns $0$ with the context representing AAD $A \mathbin{+\!\!+} a$. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmAllLib`, and for every CPU, every placement and hook table with `EnvOk`, the placed function meets the contract on the semantics with CPU features (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's read-only data lent to the call (bundle `AesGcmDebianAll_Spec`). The context representation is `gcmRepAll` (bundle `AesGcmDebianAll_GcmRep`), over every configuration `cfg` (AES implementation and GHASH implementation).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_aad of the compiled object libcrypto-lib-gcm128.o (Debian OpenSSL 3.5.9, arm64)

import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep

namespace AesGcmDebianAll

theorem gcm_aad_ok :
    publicOk "CRYPTO_gcm128_aad" (gcmAadSpec 64 gcmRepAll) := by
  sorry

end AesGcmDebianAll
