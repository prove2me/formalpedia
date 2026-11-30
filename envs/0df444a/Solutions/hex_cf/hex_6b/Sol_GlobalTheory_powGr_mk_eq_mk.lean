-- Prove2me | solution 1 for GlobalTheory.powGr.mk_eq_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:57:19.924266+00:00
-- url     : https://prove2.me/submissions/ce473cea-6995-41e2-8b88-68146d2dec98

import Mathlib
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory
variable {R : Type*} [CommRing R]
open GlobalTheory.powGr
variable (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] (a : ℕ)
variable {I M a}
namespace GlobalTheory.powGr
theorem _root_.solution (x y : ↥(I ^ a • ⊤ : Submodule R M)) :
    mk I M a x = mk I M a y ↔ (x : M) - y ∈ (I ^ (a + 1) • ⊤ : Submodule R M) :=
  Submodule.Quotient.eq _
end GlobalTheory.powGr
