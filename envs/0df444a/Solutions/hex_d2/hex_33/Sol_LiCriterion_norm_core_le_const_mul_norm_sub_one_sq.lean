-- Prove2me | solution 1 for LiCriterion.norm_core_le_const_mul_norm_sub_one_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:07:10.615806+00:00
-- url     : https://prove2.me/submissions/1785e7b4-4657-4133-8367-bacd3e373e7e

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Theorems.hex_70.hex_7b.Thm_LiCriterion_core_eq_neg_sq_div
import Theorems.hex_09.hex_cf.Thm_LiCriterion_norm_le_three_halves_of_norm_sub_one_le_half
import Theorems.hex_b7.hex_ce.Thm_LiCriterion_one_half_le_norm_of_norm_sub_one_le_half

set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section
namespace LiCriterion
theorem _root_.solution (m : ℕ) {w : ℂ} (hw : ‖w - 1‖ ≤ (1 / 2 : ℝ)) :
    ‖core m w‖ ≤ ((2 : ℝ) ^ m) * (∑ i ∈ Finset.range m, ((3 / 2 : ℝ) ^ i)) ^ 2 * ‖w - 1‖ ^ 2 := by
  have hw_upper : ‖w‖ ≤ (3 / 2 : ℝ) := norm_le_three_halves_of_norm_sub_one_le_half (w := w) hw
  have hw_lower : (1 / 2 : ℝ) ≤ ‖w‖ := one_half_le_norm_of_norm_sub_one_le_half (w := w) hw
  have hw_ne : w ≠ 0 := by
    have : (0 : ℝ) < ‖w‖ := lt_of_lt_of_le (by norm_num) hw_lower
    exact (norm_pos_iff).1 this
  -- geometric sum bound: ‖∑_{i<m} w^i‖ ≤ ∑_{i<m} (3/2)^i
  have hsum_w : ‖∑ i ∈ Finset.range m, w ^ i‖ ≤ ∑ i ∈ Finset.range m, ((3 / 2 : ℝ) ^ i) := by
    refine (norm_sum_le (Finset.range m) (fun i => w ^ i)).trans ?_
    refine Finset.sum_le_sum ?_
    intro i hi
    have : ‖w ^ i‖ = ‖w‖ ^ i := by simp [norm_pow]
    have hpow : ‖w‖ ^ i ≤ (3 / 2 : ℝ) ^ i := pow_le_pow_left₀ (norm_nonneg w) hw_upper i
    simpa [this] using hpow
  -- inverse power bound: ‖(w^m)⁻¹‖ ≤ 2^m
  have hinv_pow : ‖(w ^ m)⁻¹‖ ≤ (2 : ℝ) ^ m := by
    have hpow : (1 / 2 : ℝ) ^ m ≤ ‖w‖ ^ m := pow_le_pow_left₀ (by positivity) hw_lower m
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := pow_pos (by norm_num) m
    have : (1 : ℝ) / (‖w‖ ^ m) ≤ (1 : ℝ) / ((1 / 2 : ℝ) ^ m) :=
      one_div_le_one_div_of_le hpos hpow
    simpa [norm_inv, norm_pow] using this
  -- bound ‖w^m - 1‖ via geometric sum
  have hgeom : ‖w ^ m - 1‖ ≤ (∑ i ∈ Finset.range m, ((3 / 2 : ℝ) ^ i)) * ‖w - 1‖ := by
    have hmul : ‖w ^ m - 1‖ = ‖∑ i ∈ Finset.range m, w ^ i‖ * ‖w - 1‖ := by
      have := geom_sum_mul (R := ℂ) w m
      have : w ^ m - 1 = (∑ i ∈ Finset.range m, w ^ i) * (w - 1) := by
        simpa [eq_comm] using this
      simp [this]
    have := mul_le_mul_of_nonneg_right hsum_w (norm_nonneg (w - 1))
    simpa [hmul, mul_assoc] using this
  have hcore : core m w = -((w ^ m - 1) ^ 2) / (w ^ m) := by
    simpa [pow_two] using core_eq_neg_sq_div m w hw_ne
  -- final estimate
  calc
    ‖core m w‖ = ‖-((w ^ m - 1) ^ 2) / (w ^ m)‖ := by simp [hcore]
    _ = ‖((w ^ m - 1) ^ 2) / (w ^ m)‖ := by simp
    _ = ‖(w ^ m - 1) ^ 2‖ * ‖(w ^ m)⁻¹‖ := by simp [div_eq_mul_inv]
    _ = (‖w ^ m - 1‖ ^ 2) * ‖(w ^ m)⁻¹‖ := by simp [pow_two]
    _ ≤ (((∑ i ∈ Finset.range m, ((3 / 2 : ℝ) ^ i)) * ‖w - 1‖) ^ 2) * ‖(w ^ m)⁻¹‖ := by
          gcongr
    _ ≤ (((∑ i ∈ Finset.range m, ((3 / 2 : ℝ) ^ i)) * ‖w - 1‖) ^ 2) * ((2 : ℝ) ^ m) := by
          gcongr
    _ = ((2 : ℝ) ^ m) * (∑ i ∈ Finset.range m, ((3 / 2 : ℝ) ^ i)) ^ 2 * ‖w - 1‖ ^ 2 := by
          ring
end LiCriterion
