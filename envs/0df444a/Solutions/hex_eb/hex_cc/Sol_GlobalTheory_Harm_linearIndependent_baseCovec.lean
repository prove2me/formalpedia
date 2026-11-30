-- Prove2me | solution 1 for GlobalTheory.Harm.linearIndependent_baseCovec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:34:27.886561+00:00
-- url     : https://prove2.me/submissions/877b8398-a9a9-46b4-b6f2-4175b261ea97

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
namespace GlobalTheory.Harm
theorem _root_.solution (h : p + q ≤ n) : LinearIndependent R (baseCovec R h) := by
  have := (Pi.basisFun R (Fin n)).linearIndependent.comp _
    (Fin.castLE_injective (by omega : p ≤ n))
  convert this using 1; ext1 a; simp [baseCovec]
end GlobalTheory.Harm
