-- Prove2me | solution 1 for PriorAgnosticAgg.corollary_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:45:39.238567+00:00
-- url     : https://prove2.me/submissions/74383a73-7f9e-418d-a2c0-c1501e585fe9

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
import Theorems.hex_f4.hex_8d.Thm_PriorAgnosticAgg_corollary_4_1_lower
import Theorems.hex_e5.hex_82.Thm_PriorAgnosticAgg_RegBO_fPre_le

universe u
namespace PriorAgnosticAgg
open MeasureTheory

lemma wavg_mem {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : (a * x + b * y) / (a + b) ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1)) (by linarith)
  · rw [div_le_one (by linarith)]; nlinarith [hx.2, hy.2]

lemma precision_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < precision x := by
  unfold precision; exact div_pos one_pos (mul_pos h0 (by linarith))

lemma fPre_isAggFn : IsAggFn fPre := by
  intro x₁ hx₁ x₂ hx₂
  unfold fPre
  split_ifs with h1 h2 h3
  · norm_num
  · norm_num
  · norm_num
  · push_neg at h2 h3
    exact wavg_mem (precision_pos h2.1 h3.1) (precision_pos h2.2 h3.2) hx₁ hx₂
  · push_neg at h2 h3
    exact wavg_mem (Real.sqrt_pos.2 (precision_pos h2.1 h3.1))
      (Real.sqrt_pos.2 (precision_pos h2.2 h3.2)) hx₁ hx₂

lemma fPre_measurable : Measurable (Function.uncurry fPre) := by
  unfold fPre Function.uncurry precision
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
    (Measurable.ite ?_ measurable_const (Measurable.ite ?_ ?_ ?_)))
  · exact ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd)).union
      ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_snd measurable_const))
  · exact (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  · exact (measurableSet_le measurable_const measurable_fst).union
      (measurableSet_le measurable_const measurable_snd)
  · exact measurableSet_le (by fun_prop) measurable_const
  · fun_prop
  · fun_prop

theorem corollary_4_1_main :
    ((((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) ≤ ⨅ f : {f : ℝ → ℝ → ℝ // IsAggFn f}, RegBO.{u} f.1) ∧
      ∃ f : ℝ → ℝ → ℝ, IsAggFn f ∧ Measurable (Function.uncurry f) ∧
        RegBO.{u} f = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) :=
  ⟨corollary_4_1_lower, fPre, fPre_isAggFn, fPre_measurable,
    le_antisymm RegBO_fPre_le (corollary_4_1_lower.trans (iInf_le
      (fun f : {f : ℝ → ℝ → ℝ // IsAggFn f} => RegBO.{u} f.1) ⟨fPre, fPre_isAggFn⟩))⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ((((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) ≤ ⨅ f : {f : ℝ → ℝ → ℝ // IsAggFn f}, RegBO.{u} f.1) ∧
      ∃ f : ℝ → ℝ → ℝ, IsAggFn f ∧ Measurable (Function.uncurry f) ∧
        RegBO.{u} f = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) :=
  corollary_4_1_main
