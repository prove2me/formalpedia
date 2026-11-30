-- Prove2me | solution 1 for GlobalTheory.Harm.ringHom_xMinor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:37:07.834677+00:00
-- url     : https://prove2.me/submissions/b1787ae4-c440-4293-b2b2-193c7b9d86a5

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan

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
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype κ'] (F : Poly R T p q κ →+* Poly S T p q κ') (t : T) (i : Fin p)
    (ε : Fin p → κ → R) (ε' : Fin p → κ' → S)
    (h : ∀ a b, F (xForm t a (ε b)) = xForm t a (ε' b)) : F (xMinor t i ε) = xMinor t i ε' := by
  rw [xMinor, RingHom.map_det]; congr 1; ext1 a b; exact h _ _
end GlobalTheory.Harm
