-- Prove2me | Theorems.hex_35.hex_56.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_gmult_v8
-- name    : AesGcmDebianCt.ctPublicCallOk_gcm_gmult_v8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T23:49:30.288783+00:00
-- url     : https://prove2.me/theorems/35566450-7f94-5499-b20e-e9da86773393
-- title:
--   ghashv8-armx.pl, gcm_gmult_v8 — constant time in Xi and the table (Debian's OpenSSL, AArch64)
-- statement:
--   The exported function `gcm_gmult_v8(Xi, Htable)` (`x0`, `x1`) of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified) is constant-time at a call: `ctPublicCallOk "gcm_gmult_v8" 2 gmultPre roPub gmultPost` (bundle `AesGcmDebianCt_Calls`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`), under every placement and hook table with `EnvOk`.
--
--   In detail: take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers `x0`, `x1`, so the same `Xi` and `Htable`; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, `gmultPre` for its own ghost value $(ro, xi, ht)$: the 16 owned bytes $xi$ at `Xi` and 192 bytes $ht$ at `Htable` (owned or read-only, by $ro$). Suppose the two ghost values agree on $ro$. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet `gmultPost`: 16 bytes written at `Xi` and the table unchanged, in each run with the library's data objects in their initial state and the caller's frame. This holds whatever $xi$ and the table. No stack is used, and the table need not have been built by `gcm_init_v8`.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/asm/ghashv8-armx.pl lines 300-304 (gcm_gmult_v8)

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_gcm_gmult_v8 :
    ctPublicCallOk "gcm_gmult_v8" 2 gmultPre roPub gmultPost := by
  sorry

end AesGcmDebianCt
