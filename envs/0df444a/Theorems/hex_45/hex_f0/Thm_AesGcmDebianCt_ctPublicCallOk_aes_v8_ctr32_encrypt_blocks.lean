-- Prove2me | Theorems.hex_45.hex_f0.Thm_AesGcmDebianCt_ctPublicCallOk_aes_v8_ctr32_encrypt_blocks
-- name    : AesGcmDebianCt.ctPublicCallOk_aes_v8_ctr32_encrypt_blocks
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T23:50:40.672+00:00
-- url     : https://prove2.me/theorems/45f01fc7-586f-5c7e-94e1-7e6b504a63bd
-- title:
--   aesv8-armx.pl, aes_v8_ctr32_encrypt_blocks — constant time in the data, the counter and the round keys (Debian's OpenSSL, AArch64)
-- statement:
--   The exported function `aes_v8_ctr32_encrypt_blocks(in, out, blocks, key, ivec)` (`x0`–`x4`) of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified) is constant-time at a call: `ctPublicCallOk "aes_v8_ctr32_encrypt_blocks" 5 (ctr32Pre 16) ctr32Pub (ctr32Post 16)` (bundle `AesGcmDebianCt_Calls`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`), under every placement and hook table with `EnvOk`.
--
--   In detail: take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers `x0`–`x4`, so the same pointers and the same `blocks`; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, `ctr32Pre 16` for its own ghost value $(io, roK, roV, ks, x, o, ivb)$: at least one block, the $16 \cdot$ `blocks` bytes $x$ at `in` and as many bytes $o$ at `out` (in place when $io$ is `none`, otherwise separate buffers), at most $2^{36}$ bytes, 244 bytes $ks$ at `key` with round count 10, 12 or 14 (`KsOk`), the 16-byte counter block $ivb$ at `ivec` (the key and the counter block each owned or read-only, by $roK$, $roV$), and a 16-byte stack frame. Suppose the two ghost values agree on $io$, $roK$, $roV$ and the round count. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet `ctr32Post 16`: `16 · blocks` bytes written at `out` (at `in` in place), the input, the key bytes and the counter block unchanged, and the stack frame (`ctr32Ret`), in each run with the library's data objects in their initial state and the caller's frame. This holds whatever the data, the round keys and the counter block, including a 32-bit counter that wraps.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), include/crypto/aes_platform.h line 117 (HWAES_ctr32_encrypt_blocks), implemented by aes_v8_ctr32_encrypt_blocks of crypto/aes/asm/aesv8-armx.pl in Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_aes_v8_ctr32_encrypt_blocks :
    ctPublicCallOk "aes_v8_ctr32_encrypt_blocks" 5 (ctr32Pre 16) ctr32Pub (ctr32Post 16) := by
  sorry

end AesGcmDebianCt
