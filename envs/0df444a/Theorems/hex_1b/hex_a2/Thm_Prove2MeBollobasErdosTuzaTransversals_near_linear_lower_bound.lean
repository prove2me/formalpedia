-- Prove2me | Theorems.hex_1b.hex_a2.Thm_Prove2MeBollobasErdosTuzaTransversals_near_linear_lower_bound
-- name    : Prove2MeBollobasErdosTuzaTransversals.near_linear_lower_bound
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:28:31.90849+00:00
-- url     : https://prove2.me/theorems/1ba28d7d-776f-5720-a6dc-8c8a2070687d
-- title:
--   No fixed power saving in a transversal bound
-- statement:
--   For every real c with 0<c<1 there are C>0 and N so that for every n≥N an n-vertex graph has every maximal independent set of size at least cn, yet any transversal of those sets has size at least n exp(−C√(log n·log log n)). [Original source](https://www.erdosproblems.com/611) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-611-clique-transversals/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-611-clique-transversals/AUDIT.md)
-- source:
--   Bollobás–Erdős–Tuza, Erdős Problem 611, maximal-independent-set formulation, https://www.erdosproblems.com/611

import Definitions.hex_6c.hex_62.Def_Prove2MeBollobasErdosTuzaTransversals

open Prove2MeBollobasErdosTuzaTransversals

open scoped BigOperators

theorem Prove2MeBollobasErdosTuzaTransversals.near_linear_lower_bound (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n),
        (∀ S : Finset (Fin n), MaximalIndependent G S → c*n ≤ (S.card : ℝ)) ∧
        ∀ T : Finset (Fin n), Transversal G 0 T →
          (n : ℝ)*Real.exp (-C*Real.sqrt (Real.log n*Real.log (Real.log n))) ≤ (T.card : ℝ) := by sorry
