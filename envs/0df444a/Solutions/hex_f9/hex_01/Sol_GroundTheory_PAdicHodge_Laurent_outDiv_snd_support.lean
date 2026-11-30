-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.outDiv_snd_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:13:28.942166+00:00
-- url     : https://prove2.me/submissions/eab3140e-7748-4374-b53d-34bf9b5c3d5f

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one


attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hs : ∀ n, n < L ∨ H < n → P n = 0) (hPH : P H ≠ 0) (hLH : L ≤ H)
    (k : ℕ) : ∀ n, n < L ∨ H - 1 < n → (outDiv P H k).2 n = 0 := by
  induction k with
  | zero =>
    intro n hn
    simp only [outDiv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hnH : n = H
    · subst hnH; simp [hPH]
    · rw [Pi.single_eq_of_ne hnH, hs n (by omega), mul_zero, sub_zero]
  | succ k ih =>
    intro n hn
    simp only [outDiv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shift]
    by_cases hnH : n = H
    · subst hnH; field_simp; ring
    · rw [ih (n - 1) (by omega), hs n (by omega), mul_zero, sub_zero]
end GroundTheory.PAdicHodge.Laurent
