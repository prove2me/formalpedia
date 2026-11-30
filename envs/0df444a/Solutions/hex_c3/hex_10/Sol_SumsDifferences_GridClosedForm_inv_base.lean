-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.inv_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:15.878733+00:00
-- url     : https://prove2.me/submissions/b713f000-8bc8-4798-add9-5d14b022df2d

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_e4.hex_86.Thm_SumsDifferences_GridClosedForm_Z_zero
public import Theorems.hex_50.hex_45.Thm_SumsDifferences_GridClosedForm_Z_one
public import Theorems.hex_bc.hex_67.Thm_SumsDifferences_GridClosedForm_Z_rec

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {h : ℕ → ℕ → ℝ} {L S : ℝ}
  (hsym : ∀ i j, h i j = h j i)
  (hcx : ∀ i j, h (i + 2) j + h i j ≤ 2 * h (i + 1) j)
  (hlk : ∀ j, L + h 0 j ≤ h 1 j + h 0 (j + 1))
variable (hs : h 1 1 ≤ S)
  (hstar : 22882 * L ≤ 5820 * S + 8694 * h 1 1 + 23290 * h 0 1 + 1370 * h 0 2)
include hsym hcx hlk hs hstar
namespace SumsDifferences.GridClosedForm
theorem _root_.solution :
    (Nin - Z 2) * L ≤ Lam * S + (Z 1 - Z 2) * h 0 3 - Z 1 * h 2 3 := by
  have z2 : Z 2 = 4 * Z 1 - Z 0 := by have := Z_rec 0; push_cast at this; linarith
  rw [z2, Z_one, Z_zero]
  have hE1 := Real.exp_one_gt_d9
  have hE2 := Real.exp_one_lt_d9
  have l1 := hlk 1
  have l2 := hlk 2
  have p1 := hcx 0 1
  have p2a := hcx 0 2
  have p2b := hcx 1 2
  rw [hsym 2 1] at p1
  rw [hsym 3 2] at p2b
  have s1 : 0 ≤ h 1 1 + h 0 2 - h 0 1 - L := by linarith
  have s2 : 0 ≤ h 1 2 + h 0 3 - h 0 2 - L := by linarith
  have q1 : 0 ≤ 2 * h 1 1 - h 1 2 - h 0 1 := by linarith
  have q2 : 0 ≤ 3 * h 1 2 - 2 * h 0 2 - h 2 3 := by norm_num at p2a p2b; linarith
  have sS : 0 ≤ S - h 1 1 := by linarith
  have sT : 0 ≤ 5820 * S + 8694 * h 1 1 + 23290 * h 0 1 + 1370 * h 0 2 - 22882 * L := by linarith
  rw [← sub_nonneg]
  have key : Lam * S + (3 - exp 1 - (4 * (3 - exp 1) - 1)) * h 0 3 - (3 - exp 1) * h 2 3
      - (Nin - (4 * (3 - exp 1) - 1)) * L
      = (exp 1 - 2 - 1370 * kap) * (h 1 1 + h 0 2 - h 0 1 - L)
        + (3 * exp 1 - 8) * (h 1 2 + h 0 3 - h 0 2 - L)
        + (2 * h 1 1 - h 1 2 - h 0 1)
        + (3 - exp 1) * (3 * h 1 2 - 2 * h 0 2 - h 2 3)
        + (exp 1 + 7324 * kap) * (S - h 1 1)
        + kap * (5820 * S + 8694 * h 1 1 + 23290 * h 0 1 + 1370 * h 0 2 - 22882 * L) := by
    unfold Lam Nin kap; ring
  rw [key]
  have hk : 0 ≤ kap := by unfold kap; linarith
  have hk2 : kap ≤ 1 / 10000 := by unfold kap; linarith
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) q1) ?_) ?_) ?_
  · exact mul_nonneg (by linarith) s1
  · exact mul_nonneg (by linarith) s2
  · exact mul_nonneg (by linarith) q2
  · exact mul_nonneg (by linarith) sS
  · exact mul_nonneg hk sT
end SumsDifferences.GridClosedForm
