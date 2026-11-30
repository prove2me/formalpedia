-- Prove2me | solution 1 for UpperTheory.V.Pa.BC.common_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:41:47.164775+00:00
-- url     : https://prove2.me/submissions/104fe518-a52c-41bb-8a2d-756a05e10136

import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
import Definitions.hex_fd.hex_ee.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonField
import Definitions.hex_fd.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_CommonField
import Theorems.hex_cc.hex_4d.Thm_UpperTheory_Reformulated_B_Qe15_common_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct
namespace UpperTheory.V.Pa.BC
theorem _root_.solution :
    ∀ (B κ₁ κ₂ : Type) [CommRing B] [Field κ₁] [Field κ₂] (f₁ : B →+* κ₁) (f₂ : B →+* κ₂), RingHom.ker f₁ = RingHom.ker f₂ → ∃ (κ : Type) (_ : Field κ) (j₁ : κ₁ →+* κ) (j₂ : κ₂ →+* κ), j₁.comp f₁ = j₂.comp f₂ :=
  _root_.UpperTheory.Reformulated.B.Qe15.common_field
end UpperTheory.V.Pa.BC
