-- Prove2me | Theorems.hex_0d.hex_58.Thm_Formalism_L2_ExtraDataRecursive_tiedSK
-- name    : Formalism.L2.ExtraDataRecursive.tiedSK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:47:05.168565+00:00
-- url     : https://prove2.me/theorems/0d58223b-2657-58e7-b232-b797c4e11968
-- title:
--   Extra Data Recursive: tied SK
-- statement:
--   The Extra Data Recursive construction uses the tied SK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LayerTwoFamilyClass.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LayerTwoFamilyClass.lean#L26-L27

import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_f5.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesKernelFrame
import Definitions.hex_1c.hex_e8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RowsRowPinMin
import Definitions.hex_13.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_JointsTiedS
import Definitions.hex_6f.hex_40.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HostDatumS
import Definitions.hex_28.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesFixedValues
import Definitions.hex_56.hex_0f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_GTiedFOfC2S
import Definitions.hex_87.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LayerTwoFamilyClass
import Theorems.hex_61.hex_97.Thm_Formalism_L2_TiedRec_tiedSK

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
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}

theorem Formalism.L2.ExtraDataRecursive.tiedSK {ex : Extra D L hT Gi Gl K Y cX} (h : _root_.Formalism.L2.ExtraDataRecursive ex) : _root_.Formalism.L2.ExtraDataSelfDualKernel ex := by sorry
