-- Prove2me | solution 1 for GlobalTheory.Harm.det_mem_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:08:49.144125+00:00
-- url     : https://prove2.me/submissions/194f517e-bc98-4c47-b92b-53aafdc6d9f4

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
variable [Fintype κ] {ι ι' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution {A σ m : Type*} [CommRing A] [SetLike σ A] [SubringClass σ A]
    [Fintype m] [DecidableEq m] (s : σ) (M : Matrix m m A) (h : ∀ i j, M i j ∈ s) : M.det ∈ s := by
  rw [det_apply']
  exact sum_mem fun e _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
end GlobalTheory.Harm
