-- Prove2me | Theorems.hex_17.hex_33.Thm_AesGcmDebianCt_ctPublicCallOk_armv8_aes_gcm_encrypt_decrypt
-- name    : AesGcmDebianCt.ctPublicCallOk_armv8_aes_gcm_encrypt_decrypt
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T00:04:16.324636+00:00
-- url     : https://prove2.me/theorems/17333ecd-3219-4a27-99a3-ccc8e4034dfd
-- title:
--   cipher_aes_gcm_hw_armv8.inc, armv8_aes_gcm_encrypt and _decrypt — constant time in the data, Xi, the counter, the table and the round keys (Debian's OpenSSL, AArch64)
-- statement:
--   The exported C functions `armv8_aes_gcm_encrypt(in, out, len, key, ivec, Xi)` and `armv8_aes_gcm_decrypt` (`x0`–`x5`) of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified) are constant-time at a call: `ctPublicCallOk "armv8_aes_gcm_encrypt" 6 armv8GcmPre armv8GcmPub armv8GcmPost` and the same for `armv8_aes_gcm_decrypt` (bundle `AesGcmDebianCt_Calls`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`), under every placement and hook table with `EnvOk`.
--
--   In detail, for each of the two functions: take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers `x0`–`x5`, so the same pointers and the same `len`; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, `armv8GcmPre pl` for its own ghost value $(g, ca, cap)$ with $g = (io, roK, roH, ks, x, o, xi, ht, ivb)$: the bulk memory of the kernels (`bulkMem`: the input $x$ at `in`, with `NoSignedWrap`, and the output at `out`, 16 owned bytes at `Xi`, 192 bytes at `Xi + 32`, the owned counter block at `ivec`, the 244 key bytes at `key`) with $|x| = 16 \lfloor \text{len}/16 \rfloor$ and the round count of $ks$ 10, 12 or 14 (`KsOk`), the capability word `cap` readable where the code reads it (`armcapRes pl ca cap`) with `CapOk cap` (`ARMV8_AES`, `ARMV8_PMULL` and `ARMV8_UNROLL8_EOR3` set), and a 112-byte stack frame. Suppose the two ghost values agree on $io$, $roK$, $roH$, the round count, $ca$ and $cap$. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet `armv8GcmPost`: the same return value in the two runs, and in each the memory of the bulk call after it (`bulkBack`: `|x|` bytes written at `out`, the input unchanged, 16 bytes written at `Xi` and at `ivec`, the table and the key bytes unchanged), the capability word unchanged and the 112-byte stack frame (`armv8GcmRet`), in each run with the library's data objects in their initial state and the caller's frame. This holds whatever the data, `Xi`, the table, the counter block and the round keys.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw_armv8.inc lines 15-76 (armv8_aes_gcm_encrypt, armv8_aes_gcm_decrypt)

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_armv8_aes_gcm_encrypt_decrypt :
    ctPublicCallOk "armv8_aes_gcm_encrypt" 6 armv8GcmPre armv8GcmPub armv8GcmPost ∧
    ctPublicCallOk "armv8_aes_gcm_decrypt" 6 armv8GcmPre armv8GcmPub armv8GcmPost := by
  sorry

end AesGcmDebianCt
