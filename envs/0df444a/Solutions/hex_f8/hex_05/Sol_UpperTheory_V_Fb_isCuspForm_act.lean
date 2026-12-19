-- Prove2me | solution 1 for UpperTheory.V.Fb.isCuspForm_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:36:30.56454+00:00
-- url     : https://prove2.me/submissions/19bb1d00-8dc2-44f7-a1a7-f262601287a9

import Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Theorems.hex_e3.hex_65.Thm_UpperTheory_V_Fb_isStable_range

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
theorem _root_.solution (o : TR.Op E a) {φ : TR.Sm E a} (h : TR.IsCuspForm φ) : TR.IsCuspForm (TR.act o φ) :=
  mem_range_ofCusp.1 (isStable_range o φ (mem_range_ofCusp.2 h))
end UpperTheory.V.Fb
