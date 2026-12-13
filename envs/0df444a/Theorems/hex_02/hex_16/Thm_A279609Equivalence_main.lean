-- Prove2me | Theorems.hex_02.hex_16.Thm_A279609Equivalence_main
-- name    : A279609Equivalence.main
-- status  : Proved
-- author  : @cyx
-- created : 2026-12-13T04:58:48.350398+00:00
-- url     : https://prove2.me/theorems/02167da3-d204-57b3-abdf-0ce4c6049e46
-- title:
--   Three criteria for the Riemann hypothesis from OEIS A279609
-- statement:
--   For a positive integer $n$, let $H_n=\sum_{k=1}^n 1/k$ and let $\sigma(n)$ be the sum of its positive divisors. Define
--   $$
--   D(n)=H_n+e^{H_n}\log H_n-\sigma(n),\qquad F(n)=\lfloor D(n)\rfloor.
--   $$
--   An integer $n>1$ is **colossally abundant** if for some real $\varepsilon>0$ it maximizes $\sigma(k)/k^{1+\varepsilon}$ over all integers $k>1$. Include all tied maximizers. List these integers in increasing order.
--
--   Prove that each of the following three assertions is equivalent to the Riemann hypothesis.
--
--   1. The sequence of values $F(n)$ on this list is nondecreasing.
--   2. There is a threshold $N$ such that $F(m)\le F(n)$ for every pair of entries $N\le m<n$.
--   3. There is a single real constant $L$ such that $D(n)\ge L$ on the entire list.
--
--   The first assertion is the monotonicity conjecture for [OEIS A279609](https://oeis.org/A279609). The equivalences do not determine the truth of the Riemann hypothesis.
-- source:
--   Chen Yanxi, The Riemann hypothesis and the Lagarias difference on colossally abundant numbers, version 2, p. 1, Theorem 1 (i)–(iv), equations (1) and (2). https://hexagonmath.org/2612.01228v2 . Lean 4.33.1 sources at https://github.com/yxchen-leo/A279609-RH/tree/73d4a7aa3ce18e2d4f246a3053d3c1aeaf73880f/lean . The OEIS monotonicity formulation follows rantech-za on Left to Solve.

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

theorem A279609Equivalence.main :
    let isCA : ℕ → Prop := fun n =>
      1 < n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 < k →
        (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
          (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε)
    let gap : ℕ → ℝ := fun n =>
      (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) -
        (ArithmeticFunction.sigma 1 n : ℝ)
    (RiemannHypothesis ↔
      ∀ m n : ℕ, isCA m → isCA n → m < n → ⌊gap m⌋ ≤ ⌊gap n⌋) ∧
    (RiemannHypothesis ↔
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → isCA m → isCA n → m < n → ⌊gap m⌋ ≤ ⌊gap n⌋) ∧
    (RiemannHypothesis ↔ ∃ L : ℝ, ∀ n : ℕ, isCA n → L ≤ gap n) := by sorry
