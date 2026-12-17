-- Prove2me | Theorems.hex_2d.hex_aa.Thm_GPY_sum_tupleProdCount_sq_div_le
-- name    : GPY.sum_tupleProdCount_sq_div_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:40:49.987481+00:00
-- url     : https://prove2.me/theorems/2daa6d18-aef5-569d-91e1-4f5ee0b1be7b
-- title:
--   Reciprocal second moment of generalized divisor-counting functions
-- statement:
--   For all natural $k,Q$ with $Q\ge1$, if $\tau_{k+1}(d)$ counts ordered $(k+1)$-tuples of positive integers with product $d$, then
--
--   $$
--   \sum_{d=1}^Q\frac{\tau_{k+1}(d)^2}{d}\le(1+\log Q)^{2^{2k}}.
--   $$
--
--   This is the polylogarithmic divisor reciprocal second moment used in weighted sieve error estimates, including Maynard's equation (6.28).
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, proof of Lemma 7, equation (6.28)

import Mathlib

theorem GPY.sum_tupleProdCount_sq_div_le (k : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ Finset.Icc 1 Q,
      (((Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc 1 d)).filter
        (fun t => ∏ i, t i = d)).card : ℝ) ^ 2 / (d : ℝ) ≤
      (1 + Real.log (Q : ℝ)) ^ (2 ^ (2 * k)) := by
  sorry
