-- Prove2me | Theorems.hex_1e.hex_a1.Thm_QuantumLTF_Membership_Supplement_qht_gaussian_factorial_absorption
-- name    : QuantumLTF.Membership.Supplement.qht_gaussian_factorial_absorption
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:48:30.494648+00:00
-- url     : https://prove2.me/theorems/1ea11c80-1d66-5299-acae-018f87fc8a65
-- title:
--   Absorb Hermite normalization into a Gaussian truncation error
-- statement:
--   Use the bound (k!\le k^k) and a positive fractional power to bound the logarithm. The hypothesis (k\le M^{4/9}) makes (k\log k=O(M^{7/9})), so half of the Gaussian exponent absorbs the normalized factorial for large (M).
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_gaussian_factorial_absorption (c : ℝ) (hc : 0 < c) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ k : ℕ, (k:ℝ) ≤ M^(4/9:ℝ) →
      Real.sqrt (k.factorial:ℝ)*Real.exp (-c*M) ≤ Real.exp (-c*M/2) := by sorry
