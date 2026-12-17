-- Prove2me | Theorems.hex_41.hex_11.Thm_ModelDimension_GSph_main
-- name    : ModelDimension.GSph.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:50:16.443358+00:00
-- url     : https://prove2.me/theorems/4111c30d-b9d6-5ae0-b087-185bdadfa651
-- title:
--   GSph: main
-- statement:
--   The GSph construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L415-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L415-L440

import Mathlib
import Definitions.hex_f6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFinite
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_9c.hex_50.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GaussianSphereMeanIntegral
import Theorems.hex_c7.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_main_6557a1457b08
import Theorems.hex_1b.hex_98.Thm_P2M_GroundTheory_Heights__Heights_logCardLength_main_93130c21e0ca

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
open ModelDimension ModelDimension.GSph
noncomputable section
variable {n e : ℕ}

theorem ModelDimension.GSph.main (h : HermNorm n) (G : (Fin e × Fin n → ℂ) → ℝ)
    (hfin : gaussM (e + 1) n Set.univ < ⊤)
    (hG : IntegrableOn (fun u => G (nrmGroups h e u)) (ballProd h e)) :
    Integrable (fun π : Fin (e + 1) → Fin n → ℂ => G (nrmGroups h e (coefRows h π)))
        (gaussM (e + 1) n) ∧
      ∫ π, G (nrmGroups h e (coefRows h π)) ∂(gaussM (e + 1) n) =
        (gaussM (e + 1) n Set.univ).toReal * sphereMean h e G := by sorry
