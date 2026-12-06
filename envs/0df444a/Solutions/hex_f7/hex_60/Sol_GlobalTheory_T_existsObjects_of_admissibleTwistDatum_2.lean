-- Prove2me | solution 2 for GlobalTheory.T.existsObjects_of_admissibleTwistDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:43:55.602184+00:00
-- url     : https://prove2.me/submissions/fa4b2e56-9437-44ff-a97e-a4bce77135fc

import Mathlib
import Definitions.hex_54.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsObjectsOfAdmissibleTwistDatum
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsObjectsOfAdmissibleTwistDatumStatement
import Theorems.hex_c2.hex_78.Thm_GlobalTheory_Fc_objCP_of_recExP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ QO : Par → ∀ D : D7, Obj D → Prop, LevelPrime → RecExP QO → ObjCP (fun κ => DC.withObj (ptO (QO κ))) := by
  first | exact @GlobalTheory.Fc.objCP_of_recExP | exact GlobalTheory.Fc.objCP_of_recExP | (intros; apply GlobalTheory.Fc.objCP_of_recExP <;> assumption)
end _root_.GlobalTheory.T
