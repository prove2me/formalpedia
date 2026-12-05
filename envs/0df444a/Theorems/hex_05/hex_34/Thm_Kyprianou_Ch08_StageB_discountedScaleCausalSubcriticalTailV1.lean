-- Prove2me | Theorems.hex_05.hex_34.Thm_Kyprianou_Ch08_StageB_discountedScaleCausalSubcriticalTailV1
-- name    : Kyprianou.Ch08.StageB.discountedScaleCausalSubcriticalTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:11:15.669239+00:00
-- url     : https://prove2.me/theorems/0534d6ba-a237-563b-a209-db8821c63f7f
-- title:
--   Exponentially damped subcritical kernel for every nonnegative scale discount
-- statement:
--   For a spectrally negative bounded-variation Lévy source, at discount q≥0 and damping θ>max(0,Φ(q)), its physical drift is positive and the exponentially damped sum of the descending jump tail and q divided by physical drift is a causal nonnegative subcritical kernel. Its Laplace transform is one minus the shifted exponent net of q divided by the physical drift and the shifted frequency.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_55.hex_8a.Thm_Kyprianou_Ch08_StageB_sourceBVNormalizedTailV1
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.discountedScaleCausalSubcriticalTailV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q θ : ℝ) (hq : 0 ≤ q) (hθ : 0 < θ) (hΦ : Phi ψ q < θ) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let K := descendingJumpTail D.triplet.levyMeasure
    let κ := (Ioi (0 : ℝ)).indicator (fun x => d⁻¹ * (Real.exp (-θ*x) * (K x + q)))
    0 < d ∧ Measurable κ ∧ Integrable κ volume ∧ (∀ x, 0 ≤ κ x) ∧
      (∀ x, x ≤ 0 → κ x = 0) ∧ AntitoneOn κ (Ioi 0) ∧
      (∫ x, κ x) < 1 ∧
      (∀ b : ℝ, 0 ≤ b →
        (∫ x in Ioi (0 : ℝ), Real.exp (-b*x) * κ x) =
          1 - (ψ (θ+b) - q) / (d * (θ+b))) := by sorry
