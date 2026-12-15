-- Prove2me | Theorems.hex_48.hex_40.Thm_Noncomputability_Advances_blocklength
-- name    : Noncomputability.Advances.blocklength
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:11:23.544488+00:00
-- url     : https://prove2.me/theorems/4840f138-555c-5cbd-abfe-4380d6c59e28
-- title:
--   No computable blocklength cutoff for simultaneous capacity approximation
-- statement:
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
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, Blocklength, lines 211–231.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.blocklength (δ : ℚ) (hd : 0 < δ) (K : ℝ) (hk : 0 < K)
    (L : MatrixCode →. ℕ) (hr : Partrec L)
    (ht : ∀ s T, Encodes s T → CloseRates δ T → ∃ l ∈ L s, 0 < l) :
    ∃ s T l, Encodes s T ∧ CloseRates δ T ∧ l ∈ L s ∧ 0 < l ∧
      ∀ j : ℕ, j < l → K < T.Q - T.c j ∧
        K < T.Q - T.q j ∧ K < T.P - T.p j ∧ K < T.C - T.c j := by sorry
