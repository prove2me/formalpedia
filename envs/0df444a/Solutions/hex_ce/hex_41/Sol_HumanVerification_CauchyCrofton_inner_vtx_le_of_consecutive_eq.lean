-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.inner_vtx_le_of_consecutive_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:31:50.615262+00:00
-- url     : https://prove2.me/submissions/4d33f427-0628-4315-b06d-d5c340e97524

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Theorems.hex_56.hex_21.Thm_HumanVerification_CauchyCrofton_vtx_periodic
import Theorems.hex_f9.hex_03.Thm_HumanVerification_CauchyCrofton_inner_vtx_gt_of_between
import Theorems.hex_68.hex_90.Thm_P2M_HumanVerification_CauchyCrofton_inner_vtx_gt_of_between__b30ee5e68a2c

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution
    (h0 : (0 : Point2) ∈ interior (K : Set Point2)) {j : ℤ} {n : Point2} {d : ℝ}
    (hd : 0 < d) (h1 : (inner ℝ (vtx K A j) n : ℝ) = d)
    (h2 : (inner ℝ (vtx K A (j + 1)) n : ℝ) = d) (k : ℤ) :
    (inner ℝ (vtx K A k) n : ℝ) ≤ d := by
  have hmZ : (0 : ℤ) < A.m := by exact_mod_cast A.m_pos
  -- reduce to a representative in the window `[j, j + m)`
  set k' : ℤ := j + (k - j) % A.m with hk'
  have hk'eq : vtx K A k = vtx K A k' := by
    have hsplit : k = k' + ((k - j) / A.m) * A.m := by
      rw [hk']
      have := Int.emod_add_ediv_mul (k - j) (A.m : ℤ)
      omega
    conv_lhs => rw [hsplit]
    exact vtx_periodic_zsmul _ _
  have hk'low : j ≤ k' := by
    have := Int.emod_nonneg (k - j) (by omega : (A.m : ℤ) ≠ 0)
    omega
  have hk'high : k' < j + A.m := by
    have := Int.emod_lt_of_pos (k - j) hmZ
    omega
  rw [hk'eq]
  -- the two trivial cases
  rcases eq_or_lt_of_le hk'low with heq | hlt1
  · rw [← heq, h1]
  rcases eq_or_lt_of_le (show j + 1 ≤ k' by omega) with heq2 | hlt2
  · rw [← heq2, h2]
  -- now `j + 1 < k' < j + m`
  by_contra hcon
  push Not at hcon
  have hper : A.θ (j + A.m) = A.θ j + 2 * Real.pi := A.period j
  have hper1 : A.θ (j + 1 + A.m) = A.θ (j + 1) + 2 * Real.pi := A.period (j + 1)
  have hvper : vtx K A (j + A.m) = vtx K A j := vtx_periodic j
  have hvper1 : vtx K A (j + 1 + A.m) = vtx K A (j + 1) := vtx_periodic (j + 1)
  by_cases hspread : A.θ k' - A.θ j ≤ Real.pi
  · -- the vertex `j + 1` would be pushed strictly beyond the edge line
    have := inner_vtx_gt_of_between h0 hd (j := j) (i := j + 1) (k := k')
      (by omega) hlt2 hspread (le_of_eq h1.symm) hcon
    rw [h2] at this
    exact lt_irrefl d this
  · push Not at hspread
    -- the complementary arc is short
    have hshort : A.θ (j + A.m) - A.θ k' ≤ Real.pi := by
      rw [hper]; linarith
    have hstep : d < (inner ℝ (vtx K A (j + A.m - 1)) n : ℝ) := by
      rcases eq_or_lt_of_le (show k' ≤ j + A.m - 1 by omega) with heq3 | hlt3
      · rw [← heq3]; exact hcon
      · refine inner_vtx_gt_of_between' h0 hd (j := k') (i := j + A.m - 1) (k := j + A.m)
          hlt3 (by omega) hshort hcon ?_
        rw [hvper, h1]
    -- and then the vertex `j + m` is pushed beyond, a contradiction
    have hspread2 : A.θ (j + A.m + 1) - A.θ (j + A.m - 1) ≤ Real.pi := by
      have g1 := A.gap_lt (j + A.m - 1)
      have g2 := A.gap_lt (j + A.m)
      have e1 : j + A.m - 1 + 1 = j + A.m := by ring
      rw [e1] at g1
      linarith
    have hend : (inner ℝ (vtx K A (j + A.m + 1)) n : ℝ) = d := by
      have : vtx K A (j + A.m + 1) = vtx K A (j + 1) := by
        have : j + A.m + 1 = j + 1 + A.m := by ring
        rw [this, hvper1]
      rw [this, h2]
    have := inner_vtx_gt_of_between' h0 hd (j := j + A.m - 1) (i := j + A.m) (k := j + A.m + 1)
      (by omega) (by omega) hspread2 hstep (le_of_eq hend.symm)
    rw [hvper, h1] at this
    exact lt_irrefl d this
end HumanVerification.CauchyCrofton
