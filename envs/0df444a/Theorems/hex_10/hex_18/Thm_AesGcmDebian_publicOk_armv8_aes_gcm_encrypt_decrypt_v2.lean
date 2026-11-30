-- Prove2me | Theorems.hex_10.hex_18.Thm_AesGcmDebian_publicOk_armv8_aes_gcm_encrypt_decrypt_v2
-- name    : AesGcmDebian.publicOk_armv8_aes_gcm_encrypt_decrypt_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T11:48:31.048131+00:00
-- url     : https://prove2.me/theorems/1018ae14-8827-5a90-8d7b-f715f864052a
-- title:
--   cipher_aes_gcm_hw_armv8.inc, armv8_aes_gcm_encrypt and _decrypt — process the whole blocks of the input with the unroll8 kernel for the key size and return their byte count
-- statement:
--   Total correctness of the exported C functions `armv8_aes_gcm_encrypt` and `armv8_aes_gcm_decrypt(in, out, len, key, ivec, Xi)` (`x0`–`x5`) in Debian's AArch64 object code of OpenSSL's `cipher_aes_gcm_hw_armv8.inc`, under the contracts `armv8GcmSpecNoWrap true pl` and `armv8GcmSpecNoWrap false pl`, each `publicOk` (bundle `AesGcmDebian_InputNoWrap`: `armv8GcmSpec` of bundle `AesGcmDebian_Spec` with one more precondition): for every placement `pl` of `opensslDebianAesGcmLib` and every hook table with `EnvOk`, at each function's address, for every frame and every entry state satisfying the precondition, execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's data objects lent and handed back unchanged. Ghost $(g, cap)$, $g = (io, roK, roH, key, ks, x, o, xi, H, ivb)$ with `BulkOk 0 g`.
--   - **Before:** an `AES_KEY` with `KeySchedOk key ks` at `key`, for any AES key (16, 24 or 32 bytes); the input $x$ at `in` with $|x| = 16\lfloor len/16 \rfloor$ and `NoSignedWrap in |x|` (the address `in` read as a signed 64-bit integer, plus $|x|$, is at most $2^{63}$), $|x| \le 2^{36}$, and as many bytes $o$ at `out`, in place or in separate buffers; the 16-byte accumulator $xi$ at `Xi`, `htable H` at `Xi + 32`, the counter block $ivb$ at `ivec`; the capability word $cap$ of `OPENSSL_armcap_P`, readable where the code reads it (`armcapRes pl cap`), with `CapOk cap` (`ARMV8_AES`, `ARMV8_PMULL` and `ARMV8_UNROLL8_EOR3` set); a 112-byte stack frame.
--   - **After:** `x0` $= |x|$; $y = \mathrm{GCTR}_K(ivb, x)$ at `out`; at `Xi` GHASH continued over the ciphertext ($y$ for `_encrypt`, $x$ for `_decrypt`); at `ivec` the block advanced by $|x|/16$ increments; everything else handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw_armv8.inc lines 15–76 (armv8_aes_gcm_encrypt, armv8_aes_gcm_decrypt)

import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap

namespace AesGcmDebian

theorem publicOk_armv8_aes_gcm_encrypt_decrypt_v2 :
    publicOk "armv8_aes_gcm_encrypt" (armv8GcmSpecNoWrap true) ∧
    publicOk "armv8_aes_gcm_decrypt" (armv8GcmSpecNoWrap false) := by
  sorry

end AesGcmDebian
