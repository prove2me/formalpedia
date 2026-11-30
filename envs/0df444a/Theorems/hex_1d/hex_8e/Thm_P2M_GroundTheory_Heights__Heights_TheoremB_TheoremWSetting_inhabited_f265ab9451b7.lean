-- Prove2me | Theorems.hex_1d.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_TheoremWSetting_inhabited_f265ab9451b7
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_TheoremWSetting_inhabited_f265ab9451b7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:54:56.907496+00:00
-- url     : https://prove2.me/theorems/1d8ef701-83d4-40d6-8296-f6b032d2d937
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B Theorem WSetting inhabited f265ab9451b7: P2 M Ground Theory Heights  Heights Theorem B Theorem WSetting inhabited f265ab9451b7
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B Theorem WSetting inhabited f265ab9451b7 construction uses the P2 M Ground Theory Heights  Heights Theorem B Theorem WSetting inhabited f265ab9451b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L760-L762
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L760-L762

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
attribute [instance] VolumeSystem.compFintype VolumeSystem.clGroup VolumeSystem.clModule

theorem P2M_GroundTheory_Heights__Heights_TheoremB_TheoremWSetting_inhabited_f265ab9451b7 : TheoremWSetting d1 (sampleSystem 2 (by norm_num)) 1 40 0 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«TheoremWSetting».«inhabited» := P2M_GroundTheory_Heights__Heights_TheoremB_TheoremWSetting_inhabited_f265ab9451b7
