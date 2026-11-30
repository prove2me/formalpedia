-- Prove2me | Theorems.hex_07.hex_a3.Thm_total_variance_identity
-- name    : total_variance_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:23.724977+00:00
-- url     : https://prove2.me/theorems/07a3af2f-b703-5fe6-ac02-dbd9939f07c2
-- title:
--   total variance identity: total variance identity
-- statement:
--   Total variance identity: Var(f) = E[Var^{(i)}(f)] + Var(E^{(i)}f)
--       In our notation: Var(f) = E[condVarExceptCoord i f] + Var(condExpExceptCoord i f)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L435-L578
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L435-L578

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

theorem total_variance_identity (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf : MemLp f 2 μˢ) :
    variance f μˢ = ∫ x, condVarExceptCoord (μs := μs) i f x ∂μˢ +
                   variance (condExpExceptCoord (μs := μs) i f) μˢ := by sorry
