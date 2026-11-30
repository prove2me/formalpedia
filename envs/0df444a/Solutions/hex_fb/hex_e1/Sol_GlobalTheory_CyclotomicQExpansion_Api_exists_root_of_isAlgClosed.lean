-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.Api.exists_root_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:21.806845+00:00
-- url     : https://prove2.me/submissions/fb387cb0-689b-48e6-824f-71fad7a1f370

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open GlobalTheory.CyclotomicQExpansion.Api
attribute [local simp] coeff_cm coeff_qD
omit [Algebra ℚ Ω]
namespace GlobalTheory.CyclotomicQExpansion.Api
theorem _root_.solution [IsAlgClosed Ω] (ε : Ω →+* ℂ) {q : ℕ} (hq : 0 < q) :
    ∃ ζ : Ω, ε ζ = Complex.exp (2 * Real.pi * Complex.I / q) := by
  haveI : CharZero Ω := ε.charZero
  haveI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω q
  obtain ⟨i, -, hi⟩ := (hξ.map_of_injective ε.injective).eq_pow_of_pow_eq_one
    (Complex.isPrimitiveRoot_exp q hq.ne').pow_eq_one
  exact ⟨ξ ^ i, by rw [map_pow, hi]⟩
end GlobalTheory.CyclotomicQExpansion.Api
