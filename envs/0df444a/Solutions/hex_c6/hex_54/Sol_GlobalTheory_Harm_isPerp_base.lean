-- Prove2me | solution 1 for GlobalTheory.Harm.isPerp_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:48:15.313168+00:00
-- url     : https://prove2.me/submissions/8a11aa9c-0a11-4d43-b341-413dab1c741e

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
variable (R T)
namespace GlobalTheory.Harm
theorem _root_.solution (h : p + q ≤ n) :
    IsPerp (fun _ : T => baseCovec R h) (fun _ => baseVec R h) := fun t a b => by
  have : Fin.castLE (by omega : p ≤ n) a ≠ Fin.rev (Fin.castLE (by omega : q ≤ n) b) := by
    intro e
    have := congrArg Fin.val e
    have := a.isLt; have := b.isLt
    simp only [Fin.val_castLE, Fin.val_rev] at *; omega
  simp [baseCovec, baseVec, Pi.single_apply, this]
end GlobalTheory.Harm
