-- Prove2me | Theorems.hex_08.hex_f4.Thm_IPPComplexities_Unconditional_Diag_lower_bound
-- name    : IPPComplexities.Unconditional.Diag.lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:34:26.07292+00:00
-- url     : https://prove2.me/theorems/08f410de-501f-5341-80a6-cade7d5035e4
-- title:
--   Every IPP for the diagonal property has $q(n)+c(n)=\Omega(n/\log n)$
-- statement:
--   Let $\Pi$ be the diagonal property (definition `IPPComplexities_Unconditional_DiagAlg`) and fix the proximity parameter $\varepsilon_0=1/16$.
--
--   For every private-coin, computationally unrestricted verifier family $V$ that is valid for $\Pi$ at proximity $\varepsilon_0$ (completeness $2/3$ for members, soundness $2/3$ for inputs $\varepsilon_0$-far from $\Pi$), and all worst-case bounds $q(n)$ on the number of queries and $c(n)$ on the number of communicated bits, there are $\kappa>0$ and $N\ge 2$ such that
--
--   $$q(n)+c(n)\ \ge\ \kappa\,\frac{n}{\log_2 n}\qquad\text{for all } n\ge N.$$
--
--   This is the lower-bound clause of Theorem 1.1, for the specific property constructed in its proof.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, Theorem 1.1 (p. 1), Lemma 3.1 (p. 7), proof of Theorem 1.1 (pp. 8–9)

import Definitions.hex_d1.hex_07.Def_IPPComplexities_Unconditional_DiagAlg

namespace IPPComplexities.Unconditional.Diag

/-- Every private-coin system valid for the diagonal property at proximity 1/16 has
`q(n) + c(n) = Ω(n / log n)` eventually. -/
theorem lower_bound : ∀ (V : System) (q c : ℕ → ℕ), ValidAt LH (1 / 16) V → ResourceBounds V q c →
    ∃ (κ : ℝ) (N : ℕ), 0 < κ ∧ 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      κ * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤ (q n + c n : ℕ) := by sorry

end IPPComplexities.Unconditional.Diag
