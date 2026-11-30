-- Prove2me | Theorems.hex_3f.hex_fe.Thm_AesGcmKdw192_memAt_write
-- name    : AesGcmKdw192.memAt_write
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:33:38.030309+00:00
-- url     : https://prove2.me/theorems/3ffe9b13-8dcd-5618-8c5f-68ff9792d877
-- title:
--   AesGcmKdw192.memAt_write (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw`):
--
--   ```lean
--   theorem memAt_write {g : LG} {m0 m : Memory} (L : Layout g m0) {b : Nat} (M : MemAt g m0 m b)
--       (hb : b < g.N) (v : BitVec 128) (hv : leBytes 16 v = outB g b) :
--       MemAt g m0 (m.write128 (g.out + BitVec.ofNat 64 (16 * b)) v) (b + 1)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw192.LG`, `AesGcmKdw192.Layout`, `AesGcmKdw192.MemAt` and `AesGcmKdw192.outB` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw192.tail_run_nl` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

theorem memAt_write {g : LG} {m0 m : Memory} (L : Layout g m0) {b : Nat} (M : MemAt g m0 m b)
    (hb : b < g.N) (v : BitVec 128) (hv : leBytes 16 v = outB g b) :
    MemAt g m0 (m.write128 (g.out + BitVec.ofNat 64 (16 * b)) v) (b + 1) := by
  sorry

end AesGcmKdw192
end
