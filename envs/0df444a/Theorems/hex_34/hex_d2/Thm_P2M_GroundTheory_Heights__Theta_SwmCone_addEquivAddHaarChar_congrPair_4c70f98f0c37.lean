-- Prove2me | Theorems.hex_34.hex_d2.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_congrPair_4c70f98f0c37
-- name    : P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_congrPair_4c70f98f0c37
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:21:19.390002+00:00
-- url     : https://prove2.me/theorems/34d27ffc-4775-5270-9f7d-8953b6d46ab4
-- title:
--   P2 M Ground Theory Heights  Theta Swm Cone add Equiv Add Haar Char congr Pair 4c70f98f0c37: P2 M Ground Theory Heights  Theta Swm Cone add Equiv Add Haar Char congr Pair 4c70f98f0c37
-- statement:
--   The P2 M Ground Theory Heights  Theta Swm Cone add Equiv Add Haar Char congr Pair 4c70f98f0c37 construction uses the P2 M Ground Theory Heights  Theta Swm Cone add Equiv Add Haar Char congr Pair 4c70f98f0c37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L680-L704
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean#L680-L704

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.SwmCone
open MeasureTheory Topology Filter Matrix TensorProduct GroundTheory.Automorphic IsoFrames
open scoped ENNReal NNReal
attribute [local instance] IsoFrames.scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {n : ℕ}
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
open Measure

theorem P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_congrPair_4c70f98f0c37 (g : GL (Fin n) (R ⊗[K] E)) :
    addEquivAddHaarChar (congrPair K E R n g) = addEquivAddHaarChar (congrHom K E R n g) ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«SwmCone».«addEquivAddHaarChar_congrPair» := P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_congrPair_4c70f98f0c37
