-- Prove2me | Theorems.hex_00.hex_2c.Thm_AesGcmDebian_publicOk_unroll8_eor3_aes_gcm_dec_128_kernel
-- name    : AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-11-28T18:46:26.871112+00:00
-- url     : https://prove2.me/theorems/002cca64-543a-4b7d-b242-7fd83ef9fd03
-- title:
--   aes_platform.h, unroll8_eor3_aes_gcm_dec_128_kernel — decrypts whole blocks in counter mode under AES-128, continues GHASH over the ciphertext, and returns the byte count
-- statement:
--   Total correctness of the exported function `unroll8_eor3_aes_gcm_dec_128_kernel(in, bitlen, out, Xi, ivec, key)` (`x0`–`x5`) in Debian's AArch64 object code of OpenSSL's `aes-gcm-armv8-unroll8_64.pl`, under the contract `kernelSpec 16 false`, `publicOk` (bundle `AesGcmDebian_Spec`): for every placement of `opensslDebianAesGcmLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's data objects lent and handed back unchanged. Ghost $(io, roK, roH, key, ks, x, o, xi, H, ivb)$, with `BulkOk 16`.
--   - **Before:** `KeySchedOk key ks` with $|key| = 16$, $ks$ at `key` (owned or read-only); the input $x$ at `in`, a whole number of 16-byte blocks, $|x| \le 2^{36}$, and as many bytes $o$ at `out`, in place or in separate buffers with $x$ owned or read-only; `bitlen` $= 8|x|$; the 16-byte accumulator $xi$ owned at `Xi`; `htable H` at `Xi + 32` (owned or read-only; the 16 bytes between are not touched); the 16-byte counter block $ivb$ owned at `ivec`; an 80-byte stack frame.
--   - **After:** `x0` $= |x|$; $y = \mathrm{GCTR}_K(ivb, x)$ at `out`; at `Xi` the bytes `ghashFrom H xi x` (GHASH continued over the ciphertext $x$, the input); at `ivec` the block $\mathrm{inc}_{32}^{|x|/16}(ivb)$; the key schedule, the table and (in separate buffers) $x$ handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), include/crypto/aes_platform.h lines 127–128 and crypto/modes/asm/aes-gcm-armv8-unroll8_64.pl lines 18–20 (unroll8_eor3_aes_gcm_dec_128_kernel)

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem publicOk_unroll8_eor3_aes_gcm_dec_128_kernel :
    publicOk "unroll8_eor3_aes_gcm_dec_128_kernel" (fun _ => kernelSpec 16 false) := by
  sorry

end AesGcmDebian
