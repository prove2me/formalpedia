-- Prove2me | solution 1 for P2M_UpperTheory_V_Cm_ofKZ___d2fe7906d6e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:41:52.308926+00:00
-- url     : https://prove2.me/submissions/1f710423-e6ac-4442-93f3-68cc95cf67e8

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_d1.hex_ac.Thm_P2M_UpperTheory_V_Cm_uTC___eb0d1e2326fa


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
theorem _root_.solution (X : Lie E a) (ψ : smoothKZ E a) :
    ofKZ E a ((gkModule E a).ρ (lieEq E a X) ψ) = lie E a X (ofKZ E a ψ) := by
  rw [← uTC_ι]
  rfl
end UpperTheory.V.Cm
