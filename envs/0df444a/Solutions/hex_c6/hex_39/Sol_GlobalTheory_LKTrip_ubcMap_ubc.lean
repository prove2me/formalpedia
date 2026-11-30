-- Prove2me | solution 1 for GlobalTheory.LKTrip.ubcMap_ubc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:04:52.228082+00:00
-- url     : https://prove2.me/submissions/de11eb06-f3a5-4773-b01e-0b27ecf89b52

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
variable {C : Type} [Ring C] [Algebra ℚ C] (star : C →+* Cᵐᵒᵖ)
variable {star}
namespace GlobalTheory.LKTrip
theorem _root_.solution {R R' : Type} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R'] (f : R →ₐ[ℚ] R')
    (g : UQpts star) : ubcMap f (ubc R g) = ubc R' g := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (Algebra.TensorProduct.map f (AlgHom.id ℚ C)) ((1 : R) ⊗ₜ (((g : Cˣ × ℚˣ).1 : Cˣ) : C)) =
      (1 : R') ⊗ₜ (((g : Cˣ × ℚˣ).1 : Cˣ) : C)
    simp [Algebra.TensorProduct.map_tmul]
  · apply Units.ext
    exact f.commutes _
end GlobalTheory.LKTrip
