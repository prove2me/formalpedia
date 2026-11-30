-- Prove2me | solution 1 for GlobalTheory.Harm.minorProd_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:27:34.999605+00:00
-- url     : https://prove2.me/submissions/4edf85f6-13b0-4243-b574-f968f4dc60cf

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_75.hex_61.Thm_GlobalTheory_Harm_sum_partOf
import Theorems.hex_76.hex_e6.Thm_GlobalTheory_Harm_minorProd_isWeightedHomogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ] {M : Type*} [AddCommMonoid M]
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) :
    (minorProd c c' ε φ).IsHomogeneous (typeDegree c c') := by
  have := minorProd_isWeightedHomogeneous (fun _ _ => (1 : ℕ)) c c' ε φ
  simp only [smul_eq_mul, mul_one, sum_partOf] at this
  exact this
end GlobalTheory.Harm
