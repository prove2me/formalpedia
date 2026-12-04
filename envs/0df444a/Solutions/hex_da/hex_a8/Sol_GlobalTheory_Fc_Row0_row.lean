-- Prove2me | solution 1 for GlobalTheory.Fc.Row0.row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:44:41.744005+00:00
-- url     : https://prove2.me/submissions/74831a04-bab0-4ef5-9208-ed10327597d0

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
variable {Q Lk}
namespace GlobalTheory.Fc
namespace Row0
theorem _root_.solution {H : FamClass → Prop} (h : Row0 Q H) (Lk : LkT Bd) : Row Q Lk fun 𝒜 _ => H 𝒜 :=
  Row.map (Bd' := Bd0) (fun _ _ _ _ => PUnit.unit) (fun _ _ _ _ _ t => t) (fun _ _ _ _ _ _ => trivial) h
end Row0
end GlobalTheory.Fc
