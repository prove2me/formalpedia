-- Prove2me | Theorems.hex_31.hex_97.Thm_ChachaPolyCt_memcmpOk
-- name    : ChachaPolyCt.memcmpOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:32:40.194618+00:00
-- url     : https://prove2.me/theorems/31979b6b-cc85-5fe4-8a1b-d9029551f912
-- title:
--   mem.h, CRYPTO_memcmp — returns zero iff the byte strings are equal, in time independent of their contents
-- statement:
--   For every deterministic kernel `k` (`KernelOk`), `MemcmpOk (kernelProgram k)` (bundle `ChachaPolyCt_Leaf`): `CRYPTO_memcmp(a, b, n)`, with the pointers, the length and the return address public (and a return site of the call: one of `returnSites`, with `sp` 16-byte aligned) and both `n`-byte inputs readable (they may be secret, overlap or coincide), returns under AAPCS64 with memory unchanged outside the stack it uses, and its 32-bit result is zero exactly when the two inputs are equal; two runs that agree outside secret places have constant-time equivalent traces. The result is secret afterwards, like the caller-saved registers and the flags: a caller that makes a verdict public does so in its own contract.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/mem.cc (CRYPTO_memcmp)

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

open ChachaPolyCt

theorem ChachaPolyCt.memcmpOk :
    ∀ k, KernelOk k → MemcmpOk (kernelProgram k) := by
  sorry
