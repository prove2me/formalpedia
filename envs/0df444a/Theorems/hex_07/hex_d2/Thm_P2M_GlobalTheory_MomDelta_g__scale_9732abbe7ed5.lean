-- Prove2me | Theorems.hex_07.hex_d2.Thm_P2M_GlobalTheory_MomDelta_g__scale_9732abbe7ed5
-- name    : P2M_GlobalTheory_MomDelta_g__scale_9732abbe7ed5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:34:44.96698+00:00
-- url     : https://prove2.me/theorems/07d2a381-8194-5741-99d3-71738a776753
-- title:
--   P2 M Global Theory Mom Delta g  scale 9732abbe7ed5: P2 M Global Theory Mom Delta g  scale 9732abbe7ed5
-- statement:
--   The P2 M Global Theory Mom Delta g  scale 9732abbe7ed5 construction uses the P2 M Global Theory Mom Delta g  scale 9732abbe7ed5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DiscOneScaleRatioIdealRingAlgebraicUnit.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DiscOneScaleRatioIdealRingAlgebraicUnit.lean#L48-L50

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRingEquivApplyEqMulOfTranscendental
import Definitions.hex_cc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEqStatement
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFactsStatement
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscOneScaleRatioIdealRingAlgebraicUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomDelta
open GlobalTheory.MomOne

theorem P2M_GlobalTheory_MomDelta_g__scale_9732abbe7ed5 (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) : (scalePair L c hc).g₂ = L.g₂ / c ^ 4 := by sorry

alias «GlobalTheory».«MomDelta».«g₂_scale» := P2M_GlobalTheory_MomDelta_g__scale_9732abbe7ed5
