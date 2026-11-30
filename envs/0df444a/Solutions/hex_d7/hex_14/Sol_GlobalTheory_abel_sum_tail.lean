-- Prove2me | solution 1 for GlobalTheory.abel_sum_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:40:57.859831+00:00
-- url     : https://prove2.me/submissions/ec4d4973-4b28-4136-a70e-7019b7fa1c07

import Mathlib
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbelDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (lam x : ℕ → ℝ) (j N : ℕ) (h : j + 1 ≤ N) :
    ∑ i ∈ Finset.Icc (j + 1) N, lam i * x i =
      lam (j + 1) * (∑ l ∈ Finset.Icc (j + 1) N, x l) -
        ∑ i ∈ Finset.Ico (j + 1) N, (lam i - lam (i + 1)) * ∑ l ∈ Finset.Icc (i + 1) N, x l := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 : ∑ i ∈ Finset.Ico (j + 1) n, (lam i - lam (i + 1)) *
          ∑ l ∈ Finset.Icc (i + 1) (n + 1), x l =
        (∑ i ∈ Finset.Ico (j + 1) n, (lam i - lam (i + 1)) * ∑ l ∈ Finset.Icc (i + 1) n, x l) +
          (∑ i ∈ Finset.Ico (j + 1) n, (lam i - lam (i + 1))) * x (n + 1) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ico.mp hi
      rw [Finset.sum_Icc_succ_top (by omega)]
      ring
    have h2 : ∀ m, j + 1 ≤ m →
        ∑ i ∈ Finset.Ico (j + 1) m, (lam i - lam (i + 1)) = lam (j + 1) - lam m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ihm => rw [Finset.sum_Ico_succ_top hm, ihm]; ring
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hn,
      Finset.sum_Icc_succ_top (by omega : j + 1 ≤ n + 1) x, h1, h2 n hn, ih]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    ring
end GlobalTheory
