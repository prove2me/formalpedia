-- Prove2me | Theorems.hex_33.hex_c4.Thm_HansonWright_coordinateMask_indepFun_compl
-- name    : HansonWright.coordinateMask_indepFun_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:34.448684+00:00
-- url     : https://prove2.me/theorems/33c4af1e-7ca9-5596-a2c1-d29f7c38a538
-- title:
--   Hanson Wright: coordinate Mask indep Fun compl
-- statement:
--   The Hanson Wright construction uses the coordinate Mask indep Fun compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L265-L293
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L265-L293

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]

theorem HansonWright.coordinateMask_indepFun_compl {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (s : Finset (Fin n)) :
    (fun ω => coordinateMask ((Finset.univ : Finset (Fin n)) \ s) (randomVector X ω))
      ⟂ᵢ[μ]
    (fun ω => coordinateMask s (randomVector X ω)) := by sorry
