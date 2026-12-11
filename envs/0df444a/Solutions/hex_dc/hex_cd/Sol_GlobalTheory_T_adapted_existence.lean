-- Prove2me | solution 1 for GlobalTheory.T.adapted_existence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T05:01:40.425832+00:00
-- url     : https://prove2.me/submissions/774f97e9-27a3-460d-bfae-c198cc2e4b2f

import Mathlib
import Definitions.hex_1a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedExistence
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedExistenceStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_6b.hex_51.Thm_GlobalTheory_BigOn_Exp_adaptEx
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : AdaptEx := by
  first | exact @GlobalTheory.BigOn.Exp.adaptEx | exact GlobalTheory.BigOn.Exp.adaptEx | (intros; apply GlobalTheory.BigOn.Exp.adaptEx <;> assumption)
end _root_.GlobalTheory.T
