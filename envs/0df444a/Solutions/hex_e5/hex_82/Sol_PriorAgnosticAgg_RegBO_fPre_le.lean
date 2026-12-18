-- Prove2me | solution 1 for PriorAgnosticAgg.RegBO_fPre_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:53:30.24563+00:00
-- url     : https://prove2.me/submissions/2e4c5bab-e492-45ce-8ac8-a0bb6bafca5b

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
import Theorems.hex_0f.hex_65.Thm_PriorAgnosticAgg_RegBO_le_of_two_point
import Theorems.hex_2a.hex_74.Thm_PriorAgnosticAgg_fPre_two_point_le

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

lemma fPre_symm (x y : ℝ) : fPre x y = fPre y x := by
  unfold fPre
  rw [abs_sub_comm x y]
  split_ifs <;> first | rfl | ring1 | (exfalso; tauto)

theorem RegBO_fPre_le_main :
    RegBO.{u} fPre ≤ (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) :=
  RegBO_le_of_two_point fPre fPre_isAggFn fPre_measurable _ fPre_two_point_le
    (fun y hy α hα a ha b hb e => by
      rw [fPre_symm a y, fPre_symm b y]; exact fPre_two_point_le y hy α hα a ha b hb e)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution : RegBO.{u} fPre ≤ (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) :=
  RegBO_fPre_le_main
