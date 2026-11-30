-- Prove2me | Theorems.hex_2b.hex_70.Thm_AesGcmKdw192_tail_run_nl
-- name    : AesGcmKdw192.tail_run_nl
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:34:02.203136+00:00
-- url     : https://prove2.me/theorems/2b7089f8-b108-5105-bf0a-726c5e820c54
-- title:
--   AesGcmKdw192.tail_run_nl (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw`):
--
--   ```lean
--   theorem tail_run_nl (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
--       {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R) {s : State} {k : Nat}
--       (I : TailIn pl ex g m0 k s) (hk1 : k < g.N) (hk2 : g.N ≤ k + 8)
--       (hNL : ∀ j, j < 16 * g.N → m0.isLazyFree (g.out + BitVec.ofNat 64 j) = false) :
--       Reach (P pl ex) s (AtEnd pl ex g m0 ivP R)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.P`, `AesGcmFw.Reach`, `AesGcmKdw192.AtEnd`, `AesGcmKdw192.LG`, `AesGcmKdw192.Layout`, `AesGcmKdw192.MEnv`, `AesGcmKdw192.REnv` and `AesGcmKdw192.TailIn` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw192.run_mid` of this split imports it.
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

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem tail_run_nl (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R) {s : State} {k : Nat}
    (I : TailIn pl ex g m0 k s) (hk1 : k < g.N) (hk2 : g.N ≤ k + 8)
    (hNL : ∀ j, j < 16 * g.N → m0.isLazyFree (g.out + BitVec.ofNat 64 j) = false) :
    Reach (P pl ex) s (AtEnd pl ex g m0 ivP R) := by
  sorry

end

end AesGcmKdw192
end
