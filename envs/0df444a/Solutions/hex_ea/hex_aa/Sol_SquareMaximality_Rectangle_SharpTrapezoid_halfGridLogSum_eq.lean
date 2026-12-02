-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.halfGridLogSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:09:03.634418+00:00
-- url     : https://prove2.me/submissions/559d67d2-f7eb-47d5-a2cf-3605aea74cd8

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_bb.hex_88.Thm_SquareMaximality_Rectangle_SharpTrapezoid_Chebyshev_eval_U_eq_cosine_product
import Theorems.hex_bc.hex_e6.Thm_SquareMaximality_Rectangle_SharpTrapezoid_two_mul_exp_neg_mul_sinh
import Theorems.hex_18.hex_e5.Thm_SquareMaximality_Rectangle_SharpTrapezoid_endpoint_halfLog_eq_log_sinh
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
namespace SquareMaximality.Rectangle.SharpTrapezoid
theorem _root_.solution (n : ℕ) {z : ℝ} (hz : 0 < z) :
    halfGridLogSum n z =
      ((n : ℝ) + 1) * (z - Real.log 2) +
        Real.log (1 - Real.exp (-2 * (((n : ℝ) + 1) * z))) := by
  let root : ℕ → ℝ := fun k =>
    Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
  let P : ℝ := ∏ k ∈ Finset.range n, (Real.cosh z - root k)
  have hc : 1 < Real.cosh z := Real.one_lt_cosh.mpr (ne_of_gt hz)
  have hrootPos : ∀ k ∈ Finset.range n, 0 < Real.cosh z - root k := by
    intro k _hk
    dsimp only [root]
    have hcos := Real.cos_le_one
      (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
    linarith
  have hPpos : 0 < P := by
    dsimp only [P]
    exact Finset.prod_pos fun k hk => hrootPos k hk
  have hspos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
  have hsumLog :
      (∑ k ∈ Finset.range n, Real.log (Real.cosh z - root k)) = Real.log P := by
    dsimp only [P]
    rw [Real.log_prod]
    intro k hk
    exact ne_of_gt (hrootPos k hk)
  have hcheb := Chebyshev.eval_U_eq_cosine_product n (Real.cosh z)
  change (Polynomial.Chebyshev.U ℝ n).eval (Real.cosh z) = 2 ^ n * P at hcheb
  have hU := Polynomial.Chebyshev.U_real_cosh z (n : ℤ)
  have hU' :
      (Polynomial.Chebyshev.U ℝ n).eval (Real.cosh z) * Real.sinh z =
        Real.sinh (((n : ℝ) + 1) * z) := by
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one] using hU
  have hprodSinh : Real.sinh z * P =
      Real.sinh (((n : ℝ) + 1) * z) / 2 ^ n := by
    rw [hcheb] at hU'
    have htwo : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [htwo]
    nlinarith
  let w : ℝ := ((n : ℝ) + 1) * z
  have hw : 0 < w := by dsimp only [w]; positivity
  have hcorr : 0 < 1 - Real.exp (-2 * w) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    nlinarith
  have hsinhW : Real.sinh w =
      Real.exp w * (1 - Real.exp (-2 * w)) / 2 := by
    have h := two_mul_exp_neg_mul_sinh w
    have hew : Real.exp w * Real.exp (-w) = 1 := by
      rw [← Real.exp_add]
      simp
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
    rw [← h]
    calc
      Real.sinh w * 2 =
          2 * (Real.exp w * Real.exp (-w)) * Real.sinh w := by rw [hew]; ring
      _ = Real.exp w * (2 * Real.exp (-w) * Real.sinh w) := by ring
  have hcombined : Real.sinh z * P =
      Real.exp w * (1 - Real.exp (-2 * w)) / 2 ^ (n + 1) := by
    rw [hprodSinh]
    change Real.sinh w / 2 ^ n = _
    rw [hsinhW, pow_succ]
    ring
  have hlogCombined : Real.log (Real.sinh z * P) =
      ((n : ℝ) + 1) * (z - Real.log 2) +
        Real.log (1 - Real.exp (-2 * w)) := by
    have hnum : Real.exp w * (1 - Real.exp (-2 * w)) ≠ 0 :=
      mul_ne_zero (ne_of_gt (Real.exp_pos w)) (ne_of_gt hcorr)
    have hden : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hcombined, Real.log_div hnum hden,
      Real.log_mul (ne_of_gt (Real.exp_pos w))
      (ne_of_gt hcorr), Real.log_exp, Real.log_pow]
    dsimp only [w]
    push_cast
    ring
  rw [halfGridLogSum, endpoint_halfLog_eq_log_sinh hz]
  change Real.log (Real.sinh z) +
    ∑ k ∈ Finset.range n, Real.log (Real.cosh z - root k) = _
  rw [hsumLog, ← Real.log_mul (ne_of_gt hspos) (ne_of_gt hPpos), hlogCombined]
end SquareMaximality.Rectangle.SharpTrapezoid
