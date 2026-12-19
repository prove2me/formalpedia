-- Prove2me | solution 1 for P2M_UpperTheory_V_Cm_ofKZ___61678868b012
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:38:28.101568+00:00
-- url     : https://prove2.me/submissions/a86dd5e8-1ff9-4bc8-aef8-cabf4e79eb55

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_4e.hex_a4.Thm_UpperTheory_V_Fb_finEmb_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Cm
open Fb (Stab)
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Cm
theorem _root_.solution (k : GL (Fin a) (Af E)) (ψ : smoothKZ E a) :
    ofKZ E a (finRepKZ E a k ψ) = GlobalTheory.CuspRep.finRep E a k (ofKZ E a ψ) :=
  Subtype.ext (funext fun g => congrArg (fun f : GL (Fin a) (Af E) →* GA E a => ψ.1 (g * f k)) Fb.finEmb_eq)
end UpperTheory.V.Cm
