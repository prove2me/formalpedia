-- Prove2me | solution 1 for GlobalTheory.Harm.rowForm_isWeightedHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:35:26.094933+00:00
-- url     : https://prove2.me/submissions/a78b8b0a-916d-4397-9943-a59720d4ad43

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
variable [Fintype κ] {M : Type*} [AddCommMonoid M]
namespace GlobalTheory.Harm
theorem _root_.solution (w : T → Fin p ⊕ Fin q → M) (t : T) (r : Fin p ⊕ Fin q)
    (v : κ → R) : IsWeightedHomogeneous (rowWeight w) (rowForm t r v) (w t r) :=
  IsWeightedHomogeneous.sum _ _ _ fun k _ =>
    (isWeightedHomogeneous_X R (rowWeight w) (t, r, k)).C_mul _
end GlobalTheory.Harm
