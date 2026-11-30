-- Prove2me | solution 1 for condExpExceptCoord_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:55:07.530644+00:00
-- url     : https://prove2.me/submissions/4b8c7251-129f-43fe-b96b-1a55c6c61517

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
omit [∀ (i : Fin n), IsProbabilityMeasure (μs i)]
theorem _root_.solution (x : Fin n → Ω) (y : Ω) :
    condExpExceptCoord (μs := μs) i f (Function.update x i y) =
    condExpExceptCoord (μs := μs) i f x := by
  unfold condExpExceptCoord
  congr 1 with z
  -- update (update x i y) i z = update x i z by Function.update_idem
  rw [Function.update_idem]
