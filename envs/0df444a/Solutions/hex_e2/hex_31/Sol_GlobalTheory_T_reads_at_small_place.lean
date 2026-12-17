-- Prove2me | solution 1 for GlobalTheory.T.reads_at_small_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:41:11.397836+00:00
-- url     : https://prove2.me/submissions/df6262a8-bbca-4fa0-85be-52aff7ff135c

import Mathlib
import Definitions.hex_67.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsAtSmallPlace
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsAtSmallPlaceStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_36.hex_0c.Thm_GlobalTheory_FrameRead_reads_of_small


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : InRange fun _ _ _ _ p j P W w => SmallAt p j P w → ReadsAt p j P W w := by
  first | exact @GlobalTheory.FrameRead.reads_of_small | exact GlobalTheory.FrameRead.reads_of_small | (intros; apply GlobalTheory.FrameRead.reads_of_small <;> assumption)
end _root_.GlobalTheory.T
