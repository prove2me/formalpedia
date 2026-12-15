-- Prove2me | Theorems.hex_36.hex_20.Thm_ApproxStabilizerRank_sharp_lower_bound
-- name    : ApproxStabilizerRank.sharp_lower_bound
-- status  : Open
-- author  : @wdaochen
-- created : 2026-12-15T19:35:32.058757+00:00
-- url     : https://prove2.me/theorems/36204fa1-eda5-53f5-98a0-2154fa2acfcc
-- title:
--   Sharp constant-error lower bound for $|T\rangle^{\otimes n}$
-- statement:
--   Let $|T\rangle=(|0\rangle+e^{i\pi/4}|1\rangle)/\sqrt{2}$ and let $\chi(\psi)$ denote the least number of arbitrary stabilizer states whose complex linear combination equals $\psi$. Fix any $0<\delta<1$. There are a real constant $c_\delta>0$ and an integer $N_\delta\geq 0$ such that for every $n\geq N_\delta$ and every complex $n$-qubit vector $\psi$,
--
--   $$
--   \|\psi-|T\rangle^{\otimes n}\|_2\leq\delta\quad\Longrightarrow\quad
--   \chi(\psi)\geq c_\delta\left(\frac{1}{\cos(\pi/8)}\right)^{2n}.
--   $$
--
--   The approximant may have any norm. The stabilizer terms may be entangled and nonorthogonal. Minimizing over all such $\psi$ gives the proposed lower bound on $\chi_\delta(|T\rangle^{\otimes n})$, matching the [upper bound of Sergey Bravyi, Dan Browne, Padraic Calpin, Earl Campbell, David Gosset, and Mark Howard](https://arxiv.org/abs/1808.00128) up to a constant depending only on $\delta$.
-- source:
--   Open problem proposed for this mission. Starting point and error convention from Yinchen Liu and Huanyi Zhou, Theorem 1, https://hexagonmath.org/2612.01733v1. Matching upper bound from Sergey Bravyi, Dan Browne, Padraic Calpin, Earl Campbell, David Gosset, and Mark Howard, Quantum 3, 181 (2019), https://arxiv.org/abs/1808.00128.

import Definitions.hex_93.hex_34.Def_StabilizerRank
open StabilizerRank
open scoped BigOperators

namespace ApproxStabilizerRank
theorem sharp_lower_bound (δ : ℝ) (hδ : 0 < δ) (h₁ : δ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ψ : QState n,
      (∑ x : Bits n, ‖ψ x -
        (∏ j : Fin n, ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
                         else (1 : ℂ)) / (Real.sqrt 2 : ℂ)))‖ ^ 2) ≤ δ ^ 2 →
      c * (1 / Real.cos (Real.pi / 8)) ^ (2 * n) ≤ (stabRank ψ : ℝ) := by sorry
end ApproxStabilizerRank
