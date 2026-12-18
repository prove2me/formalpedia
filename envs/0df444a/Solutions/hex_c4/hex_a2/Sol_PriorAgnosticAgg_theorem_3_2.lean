-- Prove2me | solution 1 for PriorAgnosticAgg.theorem_3_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:11:28.403536+00:00
-- url     : https://prove2.me/submissions/f0a8d148-c4a7-433c-b284-3c44d59d873d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Theorems.hex_42.hex_e6.Thm_PriorAgnosticAgg_ci_regret_le_of_binRegret_le
import Theorems.hex_6f.hex_fc.Thm_PriorAgnosticAgg_binRegret_fAlpha_0585_le

universe u
namespace PriorAgnosticAgg
open MeasureTheory

lemma fAlpha_isAggFn (α : ℝ) : IsAggFn (fAlpha α) := by
  intro x₁ hx₁ x₂ hx₂
  unfold fAlpha
  split_ifs
  · norm_num
  · norm_num
  · norm_num
  · have h1 : 0 ≤ ((1 - x₁) / x₁) ^ α := Real.rpow_nonneg (div_nonneg (by linarith [hx₁.2])
      (by linarith [hx₁.1])) _
    have h2 : 0 ≤ ((1 - x₂) / x₂) ^ α := Real.rpow_nonneg (div_nonneg (by linarith [hx₂.2])
      (by linarith [hx₂.1])) _
    have h3 : 0 ≤ ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ α := mul_nonneg h1 h2
    constructor
    · positivity
    · rw [div_le_one (by linarith)]; linarith

lemma fAlpha_measurable (α : ℝ) : Measurable (Function.uncurry (fAlpha α)) := by
  unfold fAlpha Function.uncurry
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
    (Measurable.ite ?_ measurable_const ?_))
  · exact ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd)).union
      ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_snd measurable_const))
  · exact (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  · exact (measurableSet_le measurable_const measurable_fst).union
      (measurableSet_le measurable_const measurable_snd)
  · fun_prop

lemma prior_mem (I : Instance.{u}) : I.law.real {p | p.1 = true} ∈ Set.Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem thm32_main : RegCI.{u} (fAlpha 0.585) ≤ ((0.025512 : ℝ) : EReal) :=
  iSup₂_le fun I hCI => EReal.coe_le_coe_iff.2 <|
    ci_regret_le_of_binRegret_le _ (fAlpha_isAggFn _) (fAlpha_measurable _) I hCI _
      fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ =>
        binRegret_fAlpha_0585_le _ _ _ _ _ _ _ I.hθ.1 I.hθ.2.1 I.hθ.2.2 (prior_mem I) hu₁ hv₁ hu₂ hv₂

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution : RegCI.{u} (fAlpha 0.585) ≤ ((0.025512 : ℝ) : EReal) := thm32_main
