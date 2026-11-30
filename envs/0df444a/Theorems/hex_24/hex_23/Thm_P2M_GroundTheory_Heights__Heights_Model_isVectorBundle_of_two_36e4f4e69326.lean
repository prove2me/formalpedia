-- Prove2me | Theorems.hex_24.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Model_isVectorBundle_of_two_36e4f4e69326
-- name    : P2M_GroundTheory_Heights__Heights_Model_isVectorBundle_of_two_36e4f4e69326
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:35:00.249612+00:00
-- url     : https://prove2.me/theorems/2423743f-06d8-5263-8d78-ec3803956b47
-- title:
--   P2 M Ground Theory Heights  Heights Model is Vector Bundle of two 36e4f4e69326: P2 M Ground Theory Heights  Heights Model is Vector Bundle of two 36e4f4e69326
-- statement:
--   The P2 M Ground Theory Heights  Heights Model is Vector Bundle of two 36e4f4e69326 construction uses the P2 M Ground Theory Heights  Heights Model is Vector Bundle of two 36e4f4e69326 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadGlue.lean#L15-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadGlue.lean#L15-L38

import Mathlib
import Definitions.hex_e0.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadGlue
import Definitions.hex_25.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsIsoGlueTwo
import Definitions.hex_04.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PVectorBundleLocal
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_b9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueCoherence
import Definitions.hex_bf.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadGlue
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
open CategoryTheory AlgebraicGeometry
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Model_isVectorBundle_of_two_36e4f4e69326 {X : Scheme.{0}} {O₁ O₂ O : X.Opens} (h₁ : O₁ ≤ O) (h₂ : O₂ ≤ O)
    (hO : O ≤ O₁ ⊔ O₂) {F : (O : Scheme.{0}).Modules}
    (H₁ : IsVectorBundle ((Scheme.Modules.pullback (X.homOfLE h₁)).obj F))
    (H₂ : IsVectorBundle ((Scheme.Modules.pullback (X.homOfLE h₂)).obj F)) : IsVectorBundle F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«isVectorBundle_of_two» := P2M_GroundTheory_Heights__Heights_Model_isVectorBundle_of_two_36e4f4e69326
