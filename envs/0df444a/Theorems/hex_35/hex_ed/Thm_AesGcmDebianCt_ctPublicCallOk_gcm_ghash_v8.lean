-- Prove2me | Theorems.hex_35.hex_ed.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_ghash_v8
-- name    : AesGcmDebianCt.ctPublicCallOk_gcm_ghash_v8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T23:50:10.23814+00:00
-- url     : https://prove2.me/theorems/35ed157c-6c30-5314-be4b-9abd1d0a3d03
-- title:
--   ghashv8-armx.pl, gcm_ghash_v8 — constant time in Xi, the table and the input (Debian's OpenSSL, AArch64)
-- statement:
--   The exported function `gcm_ghash_v8(Xi, Htable, inp, len)` (`x0`–`x3`) of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified) is constant-time at a call: `ctPublicCallOk "gcm_ghash_v8" 4 ghashPre ghashPub ghashPost` (bundle `AesGcmDebianCt_Calls`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`), under every placement and hook table with `EnvOk`.
--
--   In detail: take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers `x0`–`x3`, so the same `Xi`, `Htable`, `inp` and `len`; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, `ghashPre` for its own ghost value $(roH, roI, xi, ht, m)$: the 16 owned bytes $xi$ at `Xi`, 192 bytes $ht$ at `Htable` and the bytes $m$ at `inp` (each owned or read-only, by $roH$, $roI$), with `len` $= |m|$ a nonzero multiple of 16. Suppose the two ghost values agree on $roH$ and $roI$. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet `ghashPost`: 16 bytes written at `Xi`, the table and the input bytes unchanged, in each run with the library's data objects in their initial state and the caller's frame. This holds whatever $xi$, the table and the input bytes. No stack is used.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/asm/ghashv8-armx.pl lines 355-361 (gcm_ghash_v8)

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_gcm_ghash_v8 :
    ctPublicCallOk "gcm_ghash_v8" 4 ghashPre ghashPub ghashPost := by
  sorry

end AesGcmDebianCt
