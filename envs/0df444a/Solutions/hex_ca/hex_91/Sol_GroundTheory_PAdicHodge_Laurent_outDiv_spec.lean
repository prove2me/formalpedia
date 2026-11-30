-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.outDiv_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:57:53.261834+00:00
-- url     : https://prove2.me/submissions/1876bfb3-9598-4b10-8d43-9578682f1073

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_f9.hex_6e.Thm_GroundTheory_PAdicHodge_Laurent_cmul_add_left_of_support
import Theorems.hex_93.hex_9d.Thm_GroundTheory_PAdicHodge_Laurent_cmul_shift
import Theorems.hex_1f.hex_95.Thm_GroundTheory_PAdicHodge_Laurent_shift_add
import Theorems.hex_c3.hex_9e.Thm_GroundTheory_PAdicHodge_Laurent_shift_single
import Theorems.hex_d2.hex_89.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_left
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
theorem _root_.solution (hs : ∀ n, n < L ∨ H < n → P n = 0) (hPH : P H ≠ 0) (k : ℕ) :
    cmul (outDiv P H k).1 P + (outDiv P H k).2 = Pi.single (H + k) 1 := by
  induction k with
  | zero =>
    simp only [outDiv, cmul_single_left, Nat.cast_zero, add_zero]
    funext n
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_zero]
    ring
  | succ k ih =>
    simp only [outDiv]
    rw [cmul_add_left_of_support hs, cmul_shift, cmul_single_left]
    have h2 : shift (cmul (outDiv P H k).1 P) + shift (outDiv P H k).2 =
        Pi.single (H + ((k + 1 : ℕ) : ℤ)) 1 := by
      rw [← shift_add, ih, shift_single]; congr 1; push_cast; ring
    funext n
    have := congrFun h2 n
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_zero] at this ⊢
    linear_combination this
end GroundTheory.PAdicHodge.Laurent
