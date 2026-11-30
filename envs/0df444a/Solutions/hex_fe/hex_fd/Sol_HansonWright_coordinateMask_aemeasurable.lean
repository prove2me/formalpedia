-- Prove2me | solution 1 for HansonWright.coordinateMask_aemeasurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:54:25.551974+00:00
-- url     : https://prove2.me/submissions/49a6ae61-c0fb-4f6d-b90c-96899a3a2738

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_74.hex_f8.Thm_HansonWright_measurable_subtypeMask
import Theorems.hex_0a.hex_d5.Thm_HansonWright_subtypeMask_subtype_randomVector

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω} {n : ℕ} (s : Finset (Fin n))
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (fun ω => coordinateMask s (randomVector X ω)) μ := by
  rw [← subtypeMask_subtype_randomVector s X]
  exact (measurable_subtypeMask s).aemeasurable.comp_aemeasurable
    (aemeasurable_pi_lambda _ fun i => hX_meas i)
end HansonWright
