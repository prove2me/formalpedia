-- Prove2me | Theorems.hex_41.hex_c0.Thm_StabPolytopeMagic_theorem_3
-- name    : StabPolytopeMagic.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:08.452638+00:00
-- url     : https://prove2.me/theorems/41c05337-3830-59b5-8b22-6346cb4787fe
-- title:
--   Theorem 3 — a magic typicality threshold $k_\star(d)$ exists with $\Omega(d^2/\log^2 d)\le k_\star(d)\le O(d^2)$
-- statement:
--   **Theorem 3 (Magic typicality transition).** Let $d=2^n$. There exists a magic typicality threshold $k_\star(d)$ in the sense of Eq. (9) satisfying
--   $$\Omega\Big(\frac{d^2}{\log^2 d}\Big)\le k_\star(d)\le O(d^2)\qquad(12).$$
--   Explicitly, there are a function $k_\star$ of $n$ and constants $c,C>0$ such that $k_\star$ is a magic typicality threshold (for every $\varepsilon>0$ and every environment sequence $k(n)\ge1$: eventually $k\le(1-\varepsilon)k_\star$ implies $\Pr_{\rho\sim\pi_{d,k}}[\rho\notin\mathrm{STAB}_n]\to1$, and eventually $k\ge(1+\varepsilon)k_\star$ implies it $\to0$), and $c\,d^2/(\log d)^2\le k_\star(n)\le C\,d^2$ for every $n\ge1$.
--
--   Differences from the source:
--   - reading: "k ≤ … ⟹ Pr → 1, k ≥ … ⟹ Pr → 0 as d → ∞" (Eq. (9)) → for every environment-dimension sequence k(n) ≥ 1 whose window condition holds for all large n, the probability converges as n → ∞ (d = 2^n); reason: the paper's k = k(d) is arbitrary in the window; quantifying over all sequences is equivalent to uniform convergence over the window and covers every choice
--   - reading: Eq. (12) with O(·)/Ω(·) ("constants independent of the system size", p. 2) → explicit constants c, C > 0 chosen before n, with the bounds for every n ≥ 1; reason: the paper's asymptotic convention (p. 2); all quantities are positive and finite for n ≥ 1, so the uniform form is equivalent to the eventual one
--   - encoding: log d, log² d → Real.log d (natural logarithm) and (Real.log d)^2; reason: the base of the logarithm only changes the constants; log² d is the square of log d (page image)
--   - encoding: threshold sequence k⋆(d) → a function kstar : ℕ → ℝ of n; reason: d = 2^n determines n, so a function of d is a function of n
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Theorem 3, p. 3

import Definitions.hex_bc.hex_80.Def_StabPolytopeMagic_Typicality

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Theorem 3 (Magic typicality transition), arXiv:2609.03944v3, p. 3. Let `d = 2^n`. There exists
a magic typicality threshold `k⋆(d)` (Eq. (9)) satisfying `Ω(d²/log² d) ≤ k⋆(d) ≤ O(d²)` (Eq. (12)):
constants `0 < c, C` independent of `n` with `c d²/(log d)² ≤ k⋆ ≤ C d²` for every `n ≥ 1`. -/
theorem theorem_3 :
    ∃ kstar : ℕ → ℝ, IsMagicTypicalityThreshold kstar ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        c * ((2 : ℝ) ^ n) ^ 2 / (Real.log ((2 : ℝ) ^ n)) ^ 2 ≤ kstar n ∧
        kstar n ≤ C * ((2 : ℝ) ^ n) ^ 2 := by sorry

end StabPolytopeMagic
