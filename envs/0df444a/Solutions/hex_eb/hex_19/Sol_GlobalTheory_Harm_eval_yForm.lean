-- Prove2me | solution 1 for GlobalTheory.Harm.eval_yForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:34:24.474888+00:00
-- url     : https://prove2.me/submissions/cbace2d2-1d74-4f23-a1b1-8f2088355ae7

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
theorem _root_.solution (z : Var T p q κ → R) (t : T) (b : Fin q) (φ : κ → R) :
    eval z (yForm t b φ) = φ ⬝ᵥ fun k => z (yVar t b k) := by
  simp [yForm_apply, dotProduct]
end GlobalTheory.Harm
