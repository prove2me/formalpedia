-- Prove2me | Theorems.hex_39.hex_05.Thm_Young_Hybrid_sum_rpow_neg_le_prod
-- name    : Young.Hybrid.sum_rpow_neg_le_prod
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:17.055485+00:00
-- url     : https://prove2.me/theorems/3905da97-6642-54e8-a41e-030d90dac388
-- title:
--   Rankin's trick over smooth numbers
-- statement:
--   Rankin's trick: $\sum _{n \in  S} n^{-\varepsilon } \le  \prod _{p \mid  m} (1 - p^{-\varepsilon })^{-1}$ for any finite set $S$ of positive integers whose prime factors divide $m$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SmoothCount`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/SmoothCount.lean#L35-L58

import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.sum_rpow_neg_le_prod {ε : ℝ} (hε : 0 < ε) (m : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0 ∧ n.primeFactors ⊆ m.primeFactors) :
    ∑ n ∈ S, (n : ℝ) ^ (-ε) ≤ ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹ := by sorry
