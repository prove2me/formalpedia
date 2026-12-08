-- Prove2me | Theorems.hex_1a.hex_9e.Thm_Prove2MeThueMorseValuation_unbounded_exponent_counterexamples
-- name    : Prove2MeThueMorseValuation.unbounded_exponent_counterexamples
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:40:01.513705+00:00
-- url     : https://prove2.me/theorems/1a9ec8d3-5522-56f0-a379-bfde2eea2e2a
-- title:
--   The exact valuations for every k≥11
-- statement:
--   For every k≥11 put m=2ᵏ+1 and N=25·2^(k−3). The two Thue–Morse power coefficients at N−1 and N are nonzero and have 2-adic valuations 11 and 10 respectively. [Original source](https://arxiv.org/pdf/1703.01955) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gawron-miska-ulas-thue-morse-valuation/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gawron-miska-ulas-thue-morse-valuation/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gawron-miska-ulas-thue-morse-valuation/README.md)
-- source:
--   Gawron, Miska and Ulas, Arithmetic properties of coefficients of powers of the Thue–Morse generating series, Conjecture 5.2, https://arxiv.org/pdf/1703.01955

import Definitions.hex_9f.hex_50.Def_Prove2MeThueMorseValuation

open Prove2MeThueMorseValuation

open scoped BigOperators

theorem Prove2MeThueMorseValuation.unbounded_exponent_counterexamples (k : ℕ) (hk : 11 ≤ k) :
    let m := 2^k+1
    let N := 25*2^(k-3)
    coefficient m (N-1)≠0 ∧ coefficient m N≠0 ∧
    valuation (coefficient m (N-1))=11 ∧ valuation (coefficient m N)=10 := by sorry
