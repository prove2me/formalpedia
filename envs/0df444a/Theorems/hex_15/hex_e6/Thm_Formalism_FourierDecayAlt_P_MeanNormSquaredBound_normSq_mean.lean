-- Prove2me | Theorems.hex_15.hex_e6.Thm_Formalism_FourierDecayAlt_P_MeanNormSquaredBound_normSq_mean
-- name    : Formalism.FourierDecayAlt.P.MeanNormSquaredBound.normSq_mean
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:25:40.156223+00:00
-- url     : https://prove2.me/theorems/15e62ac1-fca7-4ee3-adb0-949fbeff4ba1
-- title:
--   Mean Norm Squared Bound: norm Sq mean
-- statement:
--   The Mean Norm Squared Bound construction uses the norm Sq mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeanNormSquaredBound.lean#L47-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeanNormSquaredBound.lean#L47-L61

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_03.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanNormSquaredBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.MeanNormSquaredBound
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.MeanNormSquaredBound.normSq_mean {X α : Type} (L : E →ₗ[ℂ] E) (k : ℂ) (hk : conj k = k) (P : Finset α)
    (c : α → ℂ) (F : Finset X) (a : X → ℂ) (u : X → α → E) :
    ((‖L (k • ∑ p ∈ P, c p • ∑ h ∈ F, a h • u h p)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ F, ∑ h' ∈ F, a h * conj (a h') *
        (k ^ 2 * ∑ p ∈ P, ∑ p' ∈ P, c p * conj (c p') * inner ℂ (L (u h' p')) (L (u h p))) := by sorry
