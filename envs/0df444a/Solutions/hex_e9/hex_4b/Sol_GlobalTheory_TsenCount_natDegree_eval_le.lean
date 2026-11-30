-- Prove2me | solution 1 for GlobalTheory.TsenCount.natDegree_eval_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:04:46.201418+00:00
-- url     : https://prove2.me/submissions/46e8bde0-7d91-4f6b-af2a-5d0eafb5b98f

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
import Theorems.hex_54.hex_2f.Thm_GlobalTheory_TsenCount_sum_eq_of_mem_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.TsenCount
open Polynomial
variable {σ k : Type} [CommRing k]
namespace GlobalTheory.TsenCount
theorem _root_.solution {n d N D : ℕ} {f : MvPolynomial (Fin n) k[X]} (hf : f.IsHomogeneous d)
    (hD : ∀ s ∈ f.support, (MvPolynomial.coeff s f).natDegree ≤ D)
    (x : Fin n → k[X]) (hx : ∀ i, (x i).natDegree ≤ N) :
    (MvPolynomial.eval x f).natDegree ≤ D + d * N := by
  rw [MvPolynomial.eval_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => natDegree_mul_le.trans ?_
  refine add_le_add (hD s hs) ((natDegree_prod_le _ _).trans ?_)
  rw [← sum_eq_of_mem_support hf hs, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hx i))
end GlobalTheory.TsenCount
