-- Prove2me | solution 1 for BernoulliLSI.avg_twoPointEntropyCoord_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:27:10.377639+00:00
-- url     : https://prove2.me/submissions/2003f03d-f773-4df3-ac4a-d91fb70f4558

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Theorems.hex_98.hex_67.Thm_BernoulliLSI_twoPointEntropyCoord_le_gradientTerm
import Theorems.hex_b7.hex_aa.Thm_BernoulliLSI_twoPointEntropyCoord_nonneg

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} (j : Fin n)
    (h : (Fin n → Bool) → ℝ) :
    ∫ ε, twoPointEntropyCoord j h ε ∂(bernoulliUniform n) ≤
    ∫ ε, (h ε - h (flipCoord j ε))^2 / 2 ∂(bernoulliUniform n) := by
  apply integral_mono_of_nonneg
  · -- The two-point entropy is nonneg (a.e.)
    filter_upwards with ε
    exact twoPointEntropyCoord_nonneg j h ε
  · -- The RHS is integrable
    apply Integrable.of_finite
  · -- Pointwise bound
    apply Eventually.of_forall
    intro ε
    exact twoPointEntropyCoord_le_gradientTerm j h ε
end BernoulliLSI
