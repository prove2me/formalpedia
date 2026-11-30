-- Prove2me | solution 1 for GlobalTheory.Harm.isHarmonic_rowForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:01:46.473708+00:00
-- url     : https://prove2.me/submissions/abd8845c-2962-422b-a794-f73a67eff6c0

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns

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
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (r : Fin p ⊕ Fin q) (v : κ → R) :
    IsHarmonic (rowForm t r v : Poly R T p q κ) := fun t' a b => by
  classical
  rw [laplacian_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [pderiv_rowForm]; split_ifs <;> simp
end GlobalTheory.Harm
