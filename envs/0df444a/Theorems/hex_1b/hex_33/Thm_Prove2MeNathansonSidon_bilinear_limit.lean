-- Prove2me | Theorems.hex_1b.hex_33.Thm_Prove2MeNathansonSidon_bilinear_limit
-- name    : Prove2MeNathansonSidon.bilinear_limit
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:41.993608+00:00
-- url     : https://prove2.me/theorems/1b332424-768e-5946-9abe-ce8f7972fbf2
-- title:
--   The exact bilinear growth constant
-- statement:
--   With two nonzero integer coefficients, the ratio F(N) squared divided by N converges to the sum of the absolute coefficients divided by their greatest common divisor. [Original source](https://arxiv.org/html/2104.12711v3#S6) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/nathanson-sidon-systems/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/nathanson-sidon-systems/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/nathanson-sidon-systems/FORMALIZATION.md)
-- source:
--   Melvyn Nathanson, The Bose–Chowla argument for Sidon sets, §6(i)–(iii), https://arxiv.org/html/2104.12711v3#S6

import Definitions.hex_5c.hex_b5.Def_Prove2MeNathansonSidon

open Prove2MeNathansonSidon

open scoped BigOperators

theorem Prove2MeNathansonSidon.bilinear_limit (c : Fin 2 → ℤ) (_hnz : ∀ i, c i ≠ 0) :
    Filter.Tendsto (fun N : ℕ => (maxSize c N : ℝ)^2/(N : ℝ)) Filter.atTop
      (nhds (((c 0).natAbs + (c 1).natAbs : ℕ) /
        (Nat.gcd (c 0).natAbs (c 1).natAbs : ℝ))) := by sorry
