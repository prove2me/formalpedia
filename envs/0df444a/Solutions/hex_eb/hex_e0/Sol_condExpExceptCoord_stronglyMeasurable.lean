-- Prove2me | solution 1 for condExpExceptCoord_stronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:10:21.762473+00:00
-- url     : https://prove2.me/submissions/f14f170b-dd2d-443a-97bd-9a7b9d824e83

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
variable (i : Fin n) (f : (Fin n → Ω) → ℝ)
theorem _root_.solution (hf : StronglyMeasurable f) :
    StronglyMeasurable (condExpExceptCoord (μs := μs) i f) := by
  unfold condExpExceptCoord
  apply StronglyMeasurable.integral_prod_right
  exact hf.comp_measurable (measurable_pi_lambda _ (fun j => by
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]
      exact measurable_snd
    · have : (fun c : (Fin n → Ω) × Ω => Function.update c.1 i c.2 j) =
             (fun c => c.1 j) := by
        ext c
        exact Function.update_of_ne h c.2 c.1
      rw [this]
      exact (measurable_pi_apply j).comp measurable_fst))
