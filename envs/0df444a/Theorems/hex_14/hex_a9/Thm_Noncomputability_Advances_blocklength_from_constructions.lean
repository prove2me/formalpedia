-- Prove2me | Theorems.hex_14.hex_a9.Thm_Noncomputability_Advances_blocklength_from_constructions
-- name    : Noncomputability.Advances.blocklength_from_constructions
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:15:12.352972+00:00
-- url     : https://prove2.me/theorems/14a9753b-743d-5360-91ff-8c42b302d86b
-- title:
--   The cutoff obstruction from the three channel constructions
-- statement:
--   Assume two uniform constructions. First, a program is mapped computably to a finite permutation test whose value is one exactly when the program halts on zero. Second, a computably described family of such tests has a computable real rational channel simulation. Its minimum output entropy per use tracks the rejection probability times a growing scale, up to a baseline approximable within one bit and bounded errors uniform in the blocklength. The upper estimate is available at every stage and the converse for every sufficiently large stage of each test.
--
--   Assume also the sharing construction. It transforms tensor powers of a computably described channel into real rational channels whose coherent and Holevo rates at every length lie within a prescribed positive tolerance of a computable offset minus the source minimum output entropy per use. The logarithm of the larger dimension grows at most quadratically in the repetition count for each fixed source.
--
--   **Conclusion**
--
--   For $n\ge1$, write $q_n,p_n,c_n$ for the optimized coherent, private and Holevo information per use, in bits, allowing arbitrary joint inputs across all $n$ uses. Their suprema over $n$ define the quantum, private and classical capacities $Q,P,C$.
--
--   Fix rational $\delta>0$ and real $K>0$. Suppose an algorithm returns a positive integer $L(s)$ on every real rational Choi description $s$ of a channel satisfying $c_n-q_n\le\delta$ for all $n\ge1$. It may use the complete description, including the dimensions, and may diverge outside the promise.
--
--   For some promised channel with description $s$,
--
--   $$
--   Q-\max_{1\le j\le L(s)}c_j>K.
--   $$
--
--   In particular, at every length $1\le j\le L(s)$ on that same channel,
--
--   $$
--   Q-q_j>K,\qquad P-p_j>K,\qquad C-c_j>K.
--   $$
--
--   Even a cutoff chosen separately for each matrix can miss all three capacities by an arbitrarily large amount.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, Blocklength, lines 211–231. This is the reduction with the construction hypotheses explicit.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.blocklength_from_constructions
    (tests : HardTests) (entropy : EntropyConstruction) (share : SharingConstruction)
    (δ : ℚ) (hd : 0 < δ) (K : ℝ) (hk : 0 < K)
    (L : MatrixCode →. ℕ) (hr : Partrec L)
    (ht : ∀ s T, Encodes s T → CloseRates δ T → ∃ l ∈ L s, 0 < l) :
    ∃ s T l, Encodes s T ∧ CloseRates δ T ∧ l ∈ L s ∧ 0 < l ∧
      ∀ j : ℕ, j < l → K < T.Q - T.c j ∧
        K < T.Q - T.q j ∧ K < T.P - T.p j ∧ K < T.C - T.c j := by sorry
