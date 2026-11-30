-- Prove2me | solution 1 for GlobalTheory.LKTrip.uSimR_ubc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:15:31.621006+00:00
-- url     : https://prove2.me/submissions/6bce4533-9029-409b-bf08-0bc47e5e80f4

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
theorem _root_.solution (R : Type) [CommRing R] [Algebra ℚ R] (g : UQpts star) :
    ((uSimR R (ubc R g) : Rˣ) : R) = algebraMap ℚ R (uSimQ g : ℚ) := rfl
end GlobalTheory.LKTrip
