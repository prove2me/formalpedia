-- Prove2me | Theorems.hex_28.hex_ed.Thm_Formalism_L2_SecondLayerFamilyClass_c2s
-- name    : Formalism.L2.SecondLayerFamilyClass.c2s
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:18.463984+00:00
-- url     : https://prove2.me/theorems/28edcbb0-f600-514f-8b97-cfb8620b913e
-- title:
--   Second Layer Family Class: c2s
-- statement:
--   The Second Layer Family Class construction uses the c2s property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LayerTwoFamilyClass.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LayerTwoFamilyClass.lean#L34-L34

import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_f5.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesKernelFrame
import Definitions.hex_1c.hex_e8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RowsRowPinMin
import Definitions.hex_13.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_JointsTiedS
import Definitions.hex_6f.hex_40.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HostDatumS
import Definitions.hex_28.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesFixedValues
import Definitions.hex_56.hex_0f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_GTiedFOfC2S
import Definitions.hex_87.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LayerTwoFamilyClass
import Theorems.hex_bf.hex_85.Thm_Formalism_L2_CMDatumFamilyClass_c2s
import Theorems.hex_33.hex_48.Thm_Formalism_L2_EventuallyCompatibleFamilyClass_c2s
import Theorems.hex_73.hex_65.Thm_Formalism_L2_LayerTwoFamilyClass_c2s
import Theorems.hex_77.hex_2a.Thm_Formalism_L2_LinkedFamiliesAligned_c2s
import Theorems.hex_63.hex_6d.Thm_Formalism_L2_LinkedFamiliesFixedSide_c2s
import Theorems.hex_83.hex_ef.Thm_Formalism_L2_LinkedFamiliesKernelFrame_c2s
import Theorems.hex_42.hex_54.Thm_Formalism_L2_LinkedFamiliesOneLevel_c2s
import Theorems.hex_11.hex_9d.Thm_P2M_Formalism_L2_LinkedFamiliesKernelFrame__c2s_9df31ea3a5b0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2

theorem Formalism.L2.SecondLayerFamilyClass.c2s {eps : ℝ} {Fm : FamP eps} (h : _root_.Formalism.L2.SecondLayerFamilyClass Fm) : _root_.Formalism.L2.SecondChernLinkedClass Fm := by sorry
