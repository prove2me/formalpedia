-- Prove2me | solution 1 for P2M_UpperTheory_V_Fb_ofKZ___6b4e50855565
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:32:28.568732+00:00
-- url     : https://prove2.me/submissions/a3c610ee-3ad5-479e-b425-7103d74c3169

import Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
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
open UpperTheory UpperTheory.V UpperTheory.V.Fb
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Fb
theorem _root_.solution (k : GL (Fin a) (Af E)) (ψ : smoothKZ E a) :
    ofKZ E a (finRepKZ E a k ψ) = TR.finRep E a k (ofKZ E a ψ) :=
  Subtype.ext (funext fun g => congrArg (fun f : GL (Fin a) (Af E) →* GA E a => ψ.1 (g * f k)) finEmb_eq)
end UpperTheory.V.Fb
