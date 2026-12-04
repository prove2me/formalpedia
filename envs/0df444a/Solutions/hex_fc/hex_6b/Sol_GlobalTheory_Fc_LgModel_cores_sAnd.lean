-- Prove2me | solution 1 for GlobalTheory.Fc.LgModel.cores_sAnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:32.084063+00:00
-- url     : https://prove2.me/submissions/5f7aa17c-004b-4403-bb4f-cbc8576e653d

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
import Theorems.hex_39.hex_8b.Thm_GlobalTheory_Fc_LgModel_cores_of_passes
import Theorems.hex_00.hex_a1.Thm_GlobalTheory_Fc_LargeBaseCondition_passes
import Theorems.hex_90.hex_6b.Thm_GlobalTheory_Mem_Top_GroupRetwisting_LargeBaseConditionG_passes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.LgModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
variable {KP : ∀ B : Base, Fr B.toPre → Prop} {Q Q' R : V4.Slot} {Bd : BdT} {Lk : LkT Bd}
namespace GlobalTheory.Fc.LgModel
theorem _root_.solution (hK : GroupRetwisting.BaseCond KP) (h1 : V4.ExTrue KP Q) (h2 : V4.Export Q) (h3 : V4.Retwist Q Q') (h : LargeBaseCondition KP Q R) :
    EvG fun K => ∃ X f T c, sAnd Q' R K X f T c :=
  let p := h.passes h1 h2 h3
  cores_of_passes hK p.1 p.2.1 p.2.2
end GlobalTheory.Fc.LgModel
