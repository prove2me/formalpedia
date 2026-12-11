-- Prove2me | Theorems.hex_29.hex_a5.Thm_family053_explicit_residue_sign
-- name    : family053_explicit_residue_sign
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T12:40:44.645128+00:00
-- url     : https://prove2.me/theorems/29a5b475-7b16-5597-ad97-50601eb0c09c
-- title:
--   The sign and infinity cutoff of the Family 053 scalar residues
-- statement:
--   For each positive integer χ set t=25χ−1, n=27χ−5, and m=24χ. For the Section 6 scalar reduction, the displayed binomial expressions for the residues at zero, one and infinity add to zero. The zero-pole term has the explicit positive binomial lower bound. The infinity residue vanishes exactly when χ≥4, so in that range the residue at one is the negative of the residue at zero. The rational normalized expression at one is negative at every positive χ, including the three small cases checked explicitly. This checks the coefficient expressions after the source’s change of variable. OpenAI supplied the source reduction. Alexander Richard Towell contributed the sign audit with substantial Anthropic Claude assistance, and the Lean proof with substantial OpenAI Codex assistance. The original source and credits are in https://github.com/piiiico/openai-math-counterexamples/pull/69.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/0be619c47635662b9be0167946e8fc99669a7d15/rows/053/scalar-chain/lean

import Mathlib
open scoped BigOperators

theorem family053_explicit_residue_sign (chi : ℕ) (hc : 1 ≤ chi) :
    let t := 25*chi-1
    let n := 27*chi-5
    let m := 24*chi
    let r₀ (d : ℕ) : ℕ :=
      ∑ j ∈ Finset.range (t+1),
        if 2*j ≤ d then t.choose j * ((d-2*j)+(m-1)).choose (d-2*j) else 0
    let r₁ : ℤ :=
      ∑ j ∈ Finset.range (t+1), (t.choose j:ℤ) *
        (if 2*j ≤ n then (-1:ℤ)^(m-1) * (((n-2*j)+(m-1)).choose (m-1):ℤ)
          else ((2*j-(n+1)).choose (m-1):ℤ))
    let atInfinity : ℤ := if chi ≤ 3 then -(r₀ (3-chi):ℤ) else 0
    let denominator := (2:ℚ)^chi * 6^t * (t.factorial:ℚ)
    r₀ n =
      (∑ j ∈ Finset.range (n/2+1), t.choose j * ((n-2*j)+(m-1)).choose (n-2*j)) ∧
    (51*chi-6).choose n ≤ r₀ n ∧
    0 < r₀ n ∧
    (atInfinity = 0 ↔ 4 ≤ chi) ∧
    ((r₀ n:ℤ) + r₁ + atInfinity = 0) ∧
    (r₁:ℚ) / denominator < 0 ∧
    (4 ≤ chi → r₁ = -(r₀ n:ℤ) ∧ (r₁:ℚ) / denominator = -(r₀ n:ℚ) / denominator) := by sorry
