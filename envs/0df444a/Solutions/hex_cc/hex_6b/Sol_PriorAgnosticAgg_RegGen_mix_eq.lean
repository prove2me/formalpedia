-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_mix_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:19:11.69703+00:00
-- url     : https://prove2.me/submissions/8ce94840-8872-40f2-813b-1824d5e645e1

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_11.hex_d6.Thm_PriorAgnosticAgg_Reg_convex
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u
namespace PriorAgnosticAgg
open Set

/-- **The general-minimax aggregators form a convex set**: a mixture `t f + (1-t) g` of two measurable
general-minimax aggregation functions is general-minimax. -/
theorem RegGen_mix_eq_aux (f g : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hg : IsAggFn g)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hF : RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) (hG : RegGen.{u} g = ((1 / 4 : ℝ) : EReal)) :
    RegGen.{u} (fun x₁ x₂ => t * f x₁ x₂ + (1 - t) * g x₁ x₂) = ((1 / 4 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · have := Reg_convex.{u} f g hf hg hfm hgm t ht (fun _ => True) (1/4) (1/4) hF.le hG.le
    rw [show t * (1 / 4 : ℝ) + (1 - t) * (1 / 4) = 1 / 4 by ring] at this
    exact this
  · refine le_trans (EReal.coe_le_coe_iff.2 ?_)
      (RegGen_ge_diag.{u} (fun x₁ x₂ => t * f x₁ x₂ + (1 - t) * g x₁ x₂) (1 / 2)
        ⟨by norm_num, by norm_num⟩).2
    nlinarith [sq_nonneg (t * f (1 / 2) (1 / 2) + (1 - t) * g (1 / 2) (1 / 2) - 1 / 2)]

end PriorAgnosticAgg

open PriorAgnosticAgg Set in
theorem solution (f g : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hg : IsAggFn g)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hF : RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) (hG : RegGen.{u} g = ((1 / 4 : ℝ) : EReal)) :
    RegGen.{u} (fun x₁ x₂ => t * f x₁ x₂ + (1 - t) * g x₁ x₂) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_mix_eq_aux.{u} f g hf hg hfm hgm t ht hF hG
