-- Prove2me | Theorems.hex_00.hex_c4.Thm_ModelDimension_ConeBallLogGap_logGap_eq_ofReal_of_ne
-- name    : ModelDimension.ConeBallLogGap.logGap_eq_ofReal_of_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:59:11.52308+00:00
-- url     : https://prove2.me/theorems/00c47534-295b-5bbf-8e02-3bbabe29378f
-- title:
--   Cone Ball Log Gap: log Gap eq of Real of ne
-- statement:
--   The Cone Ball Log Gap construction uses the log Gap eq of Real of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ConeBallLogGapIntegral.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ConeBallLogGapIntegral.lean#L9-L17

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_bd.hex_b7.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ConeBallLogGapIntegral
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
open ModelDimension ModelDimension.ConeBallLogGap

theorem ModelDimension.ConeBallLogGap.logGap_eq_ofReal_of_ne {n : ℕ} (h : HermNorm n) (u : Fin n → ℂ)
    {y : EuclideanSpace ℂ (Fin n)} (hy : y ≠ 0) (hs : ∑ j, u j * h.pointOf y j ≠ 0) :
    logGap h u y = ENNReal.ofReal (Real.log (h.norm u) - fsLog h u (h.pointOf y)) ∧
      0 ≤ Real.log (h.norm u) - fsLog h u (h.pointOf y) := by sorry
