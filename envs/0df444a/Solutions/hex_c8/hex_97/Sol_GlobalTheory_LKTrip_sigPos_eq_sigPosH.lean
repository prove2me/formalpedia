-- Prove2me | solution 1 for GlobalTheory.LKTrip.sigPos_eq_sigPosH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:14:57.078334+00:00
-- url     : https://prove2.me/submissions/d9ee8182-4052-4921-aa1c-127a03bb78c4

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
namespace GlobalTheory.LKTrip
theorem _root_.solution {F : Type} [Field F] [NumberField F] [IsCMField F] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) F} (hH : (H.map (IsCMField.complexConj F : F →+* F))ᵀ = H) (τ : F →+* ℂ) :
    sigPos hH τ = sigPosH (isHermitian_gramAt hH τ) := rfl
end GlobalTheory.LKTrip
