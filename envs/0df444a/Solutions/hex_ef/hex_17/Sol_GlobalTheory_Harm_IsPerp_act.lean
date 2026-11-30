-- Prove2me | solution 1 for GlobalTheory.Harm.IsPerp.act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:14:44.256977+00:00
-- url     : https://prove2.me/submissions/27455210-b65e-4850-a074-8cbd66273eb6

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_8b.hex_a5.Thm_GlobalTheory_Harm_covecAct_dotProduct_vecAct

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
variable [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.Harm
namespace IsPerp
theorem _root_.solution {ε : T → Fin p → κ → R} {φ : T → Fin q → κ → R} (h : IsPerp ε φ)
    (g : T → GL κ R) :
    IsPerp (fun t a => covecAct (g t) (ε t a)) (fun t b => vecAct (g t) (φ t b)) := fun t a b => by
  rw [covecAct_dotProduct_vecAct, h]
end IsPerp
end GlobalTheory.Harm
