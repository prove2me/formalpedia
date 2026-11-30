-- Prove2me | Theorems.hex_39.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleNefPlusAmple_assembled_3d515e52b99e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleNefPlusAmple_assembled_3d515e52b99e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:36:44.243324+00:00
-- url     : https://prove2.me/theorems/39942cfc-a795-5eb0-9aa4-570071bd6843
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample Nef Plus Ample assembled 3d515e52b99e: P2 M Ground Theory Heights  Heights Kleiman Very Ample Nef Plus Ample assembled 3d515e52b99e
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample Nef Plus Ample assembled 3d515e52b99e construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample Nef Plus Ample assembled 3d515e52b99e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/Assembly.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/Assembly.lean#L30-L37

import Mathlib
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e6.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosed
import Definitions.hex_d3.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmplePow
import Definitions.hex_34.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PLineTwist
import Definitions.hex_17.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwistAlg
import Definitions.hex_f5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionExists
import Definitions.hex_67.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_LeadingCoeffPosCut
import Definitions.hex_5a.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleNefPlusAmple
import Definitions.hex_4b.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefProductNonneg
import Definitions.hex_c5.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefPlusAmple
import Definitions.hex_55.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Assembly
import Theorems.hex_16.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleTwistLocal_assembled_23837cb2103d
import Theorems.hex_c3.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ConservationOfDegree_assembled_0c8e694449aa
import Theorems.hex_32.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Domination_assembled_ac11246492b4
import Theorems.hex_82.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_FiniteSections_assembled_3ddba9835c60
import Theorems.hex_76.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_GeneratedAmple_assembled_fc79497a2111
import Theorems.hex_58.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_NefGeneric_assembled_b8f7987be387
import Theorems.hex_15.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_NefRestrict_assembled_6b20717aa564
import Theorems.hex_04.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_assembled_0c41c78b5fd5
import Theorems.hex_5f.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_assembled_7163f01f5a72
import Theorems.hex_bd.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_assembled_616f68c96858
import Theorems.hex_18.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SurjectiveClosed_assembled_b1509fbbb895
import Theorems.hex_ee.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TwistVanish_assembled_a3498082156e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
universe u w

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleNefPlusAmple_assembled_3d515e52b99e (hTop : SectionCount.Top.Statement.{u, w})
    (hF : SectionCount.Drop.Filt.Statement.{u, w}) (hT : SectionCount.Drop.Term.Statement.{u, w})
    (hH : SectionCount.Drop.HilbW.Statement.{u, w}) (hR : GenericPointSectionInput.Statement.{u, w})
    (hPos : VeryAmpleProductPos.Statement.{u, w}) (hL : StepThree.OnW.Lift.Statement.{u, w})
    (hG : StepThree.OnW.Gen.Statement.{u, w}) (hPt : PointGenerated.Statement.{u, w}) :
    VeryAmpleNefPlusAmple.Statement.{u, w} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmpleNefPlusAmple».«assembled» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleNefPlusAmple_assembled_3d515e52b99e
