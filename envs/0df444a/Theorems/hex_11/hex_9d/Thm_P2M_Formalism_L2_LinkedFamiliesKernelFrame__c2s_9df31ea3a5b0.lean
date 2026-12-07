-- Prove2me | Theorems.hex_11.hex_9d.Thm_P2M_Formalism_L2_LinkedFamiliesKernelFrame__c2s_9df31ea3a5b0
-- name    : P2M_Formalism_L2_LinkedFamiliesKernelFrame__c2s_9df31ea3a5b0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:17:39.041189+00:00
-- url     : https://prove2.me/theorems/119d019e-6030-56e2-a337-843c756251a9
-- title:
--   P2 M Formalism L2 Linked Families Kernel Frame  c2s 9df31ea3a5b0: P2 M Formalism L2 Linked Families Kernel Frame  c2s 9df31ea3a5b0
-- statement:
--   The P2 M Formalism L2 Linked Families Kernel Frame  c2s 9df31ea3a5b0 construction uses the P2 M Formalism L2 Linked Families Kernel Frame  c2s 9df31ea3a5b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LinkedFamiliesKernelFrame.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LinkedFamiliesKernelFrame.lean#L29-L31

import Definitions.hex_61.hex_14.Def_Formalism_LocalToGlobal_ClassSK
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_28.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesFixedValues
import Definitions.hex_d7.hex_ae.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RingSpecNormalisedCharacterEqAlt
import Definitions.hex_f5.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesKernelFrame
import Theorems.hex_77.hex_2a.Thm_Formalism_L2_LinkedFamiliesAligned_c2s
import Theorems.hex_83.hex_ef.Thm_Formalism_L2_LinkedFamiliesKernelFrame_c2s
import Theorems.hex_42.hex_54.Thm_Formalism_L2_LinkedFamiliesOneLevel_c2s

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
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism Formalism.L2

theorem P2M_Formalism_L2_LinkedFamiliesKernelFrame__c2s_9df31ea3a5b0 {eps : ℝ} {Fm : FamP eps} (h : _root_.Formalism.L2.LinkedFamiliesKernelFrame' Fm) : _root_.Formalism.L2.SecondChernLinkedClass Fm := by sorry

alias «Formalism».«L2».«LinkedFamiliesKernelFrame'».«c2s» := P2M_Formalism_L2_LinkedFamiliesKernelFrame__c2s_9df31ea3a5b0
