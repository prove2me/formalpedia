-- Prove2me | Theorems.hex_0d.hex_90.Thm_GlobalTheory_T_mahlerCoefficient_norm_le_one_iff_jets_boundedMeasureMoments
-- name    : GlobalTheory.T.mahlerCoefficient_norm_le_one_iff_jets_boundedMeasureMoments
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:07:33.013975+00:00
-- url     : https://prove2.me/theorems/0d906c4e-2c1c-5a63-8d1e-e0672b76e56c
-- title:
--   T: mahler Coefficient norm le one iff jets bounded Measure Moments
-- statement:
--   The T construction uses the mahler Coefficient norm le one iff jets bounded Measure Moments property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureMStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureMStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_9f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureMStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mahlerCoefficient_norm_le_one_iff_jets_boundedMeasureMoments : ∀ (q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (κ : Type) [Fintype κ] (v : κ → V) (G : V → ℂ), ContDiff ℂ ⊤ G → (MomInt ι v G ↔ ∀ n, ‖ι (mahler v G n)‖ ≤ 1) := by sorry
