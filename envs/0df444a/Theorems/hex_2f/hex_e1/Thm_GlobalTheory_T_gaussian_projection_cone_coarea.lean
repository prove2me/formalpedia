-- Prove2me | Theorems.hex_2f.hex_e1.Thm_GlobalTheory_T_gaussian_projection_cone_coarea
-- name    : GlobalTheory.T.gaussian_projection_cone_coarea
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:53:25.703731+00:00
-- url     : https://prove2.me/theorems/2fe19505-8dca-5430-9d17-ca38526cfefb
-- title:
--   T: gaussian projection cone coarea
-- statement:
--   The T construction uses the gaussian projection cone coarea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GaussianProjectionConeCoareaStatement.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GaussianProjectionConeCoareaStatement.lean#L9-L17

import Mathlib
import Definitions.hex_a3.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianProjectionConeCoarea
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_2b.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianProjectionConeCoareaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gaussian_projection_cone_coarea : ∀ (n m : ℕ) (h : HermNorm n) (J : Ideal (MvPolynomial (Fin n) ℂ)), IsProjPrime J → 0 < m → m ≤ n →
  (∀ᵐ π : Fin m → Fin n → ℂ, ∀ᵐ w : EuclideanSpace ℂ (Fin m), fibreCount h J π w ≠ ⊤) →
  ∀ (π : Fin m → Fin n → ℂ) (A : Set (EuclideanSpace ℂ (Fin n))), MeasurableSet A →
  ∀ g : EuclideanSpace ℂ (Fin m) → ℝ≥0∞, Measurable g →
    volume (Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1) *
        ∫⁻ y in coneSet h J ∩ A, g (linProj π y) * ENNReal.ofReal (coneJac h J π y) ∂(Measure.hausdorffMeasure ((2 * m : ℕ) : ℝ)) =
      (Measure.hausdorffMeasure ((2 * m : ℕ) : ℝ)) (Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1) *
        ∫⁻ w : EuclideanSpace ℂ (Fin m), cntOver (coneSet h J ∩ A) π w * g w := by sorry
