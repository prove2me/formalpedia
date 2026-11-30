-- Prove2me | Theorems.hex_2c.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_pullback_of_isOpenImmersion_44cff00e867b
-- name    : P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_pullback_of_isOpenImmersion_44cff00e867b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:40:59.829384+00:00
-- url     : https://prove2.me/theorems/2cd73393-c234-59ba-8f73-ba398061ffdb
-- title:
--   P2 M Ground Theory Heights  Heights Model Is Vector Bundle pullback of is Open Immersion 44cff00e867b: P2 M Ground Theory Heights  Heights Model Is Vector Bundle pullback of is Open Immersion 44cff00e
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Is Vector Bundle pullback of is Open Immersion 44cff00e867b construction uses the P2 M Ground Theory Heights  Heights Model Is Vector Bundle pullback of is Open Immersion 44cff00e867b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadBundle.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadBundle.lean#L44-L47

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_90.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsInvOpenInside
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_pullback_of_isOpenImmersion_44cff00e867b {U Y : Scheme.{u}} (g : U ⟶ Y)
    [IsOpenImmersion g] {M : Y.Modules} (hM : IsVectorBundle M) :
    IsVectorBundle ((Scheme.Modules.pullback g).obj M) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«IsVectorBundle».«pullback_of_isOpenImmersion» := P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_pullback_of_isOpenImmersion_44cff00e867b
