-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.conditioned_occupation_bounded_window_finite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:17:40.061505+00:00
-- url     : https://prove2.me/submissions/99f80912-7ac0-4f5b-b63a-f18275002de9

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (W : ℝ≥0 → ℝ) (hW : Continuous W) (hWn : ∀ a, 0 ≤ W a)
    (x b : ℝ) (hx : 0 < x) (hb : 0 ≤ b) :
    (∫⁻ y in Icc (0 : ℝ) b, ENNReal.ofReal ((y/x) *
      (W (Real.toNNReal y) - (if y < x then 0 else W (Real.toNNReal (y-x)))))) < ⊤ := by
  let V : ℝ → ℝ := W ∘ Real.toNNReal
  have hV : Continuous V := hW.comp continuous_real_toNNReal
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image hV.continuousOn (K := Icc (0 : ℝ) b) 
  have hK0 : 0 ≤ K := (hWn 0).trans (hK ⟨0,⟨le_rfl,hb⟩,by simp [V]⟩)
  have H : (∫⁻ y in Icc (0 : ℝ) b, ENNReal.ofReal ((y/x) *
      (W (Real.toNNReal y) - (if y < x then 0 else W (Real.toNNReal (y-x)))))) ≤
      ∫⁻ _y in Icc (0 : ℝ) b, ENNReal.ofReal ((b/x)*K) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    apply ENNReal.ofReal_le_ofReal
    have hWle : W (Real.toNNReal y) ≤ K := hK ⟨y,hy,rfl⟩
    have hS : 0 ≤ (if y < x then 0 else W (Real.toNNReal (y-x))) := by
      split_ifs
      · exact le_rfl
      · exact hWn _
    calc
      _ ≤ y/x*K := mul_le_mul_of_nonneg_left (sub_le_self _ hS |>.trans hWle)
        (div_nonneg hy.1 hx.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy.2 hx.le) hK0
  apply H.trans_lt
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
