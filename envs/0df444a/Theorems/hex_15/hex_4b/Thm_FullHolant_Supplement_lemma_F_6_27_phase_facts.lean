-- Prove2me | Theorems.hex_15.hex_4b.Thm_FullHolant_Supplement_lemma_F_6_27_phase_facts
-- name    : FullHolant.Supplement.lemma_F_6_27_phase_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:46:01.444835+00:00
-- url     : https://prove2.me/theorems/154b7443-bfe6-5d42-baf5-ae346637a383
-- title:
--   Theorem F.6.27 (phase facts) — squaring on odd $\mu_N$ and quadratics in the phase
-- statement:
--   Let $N \ge 3$ and let $\mu_N = \{s \in \mathbb{C} : s^N = 1\}$.
--
--   1. If $N$ is odd, squaring is injective on $\mu_N$: for $s, t \in \mu_N$, $s^2 = t^2$ implies $s = t$. Equivalently, $s \mapsto s^2$ permutes the odd-order group $\mu_N$.
--   2. If $a, b, c \in \mathbb{C}$ satisfy
--   $$a - s\,b - s^2 c = 0 \qquad \text{for every } s \in \mu_N,$$
--   then $a = b = c = 0$. A quadratic in the phase cannot vanish at the $N \ge 3$ distinct phases unless it is zero.
--   3. If $N$ is odd, then for any $\kappa, \rho \in \mathbb{C}$ the factor $1 - \kappa s^2 \rho^2$ vanishes for at most one phase $s \in \mu_N$.
--
--   These are the phase-counting steps closing the arity-six case (with the determinant factor $1 - \kappa s^2\rho_i^2$) and the empty-matching case (Step 3) in the proof that the minimum nonbinary arity is four in the odd-cyclic case.
--
--   **Formalization Note.** Membership in $\mu_N$ is written $s^N = 1$. Item 2 uses the three distinct phases $1, \zeta, \zeta^2$ for a primitive $N$-th root $\zeta$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.27, end of Step 2 ('s ↦ s² permutes the odd-order group µ_N. The last factor cannot vanish at two phases') and Step 3 ('This nonzero quadratic cannot vanish at the N ≥ 3 distinct phases'), p.F-50 (PDF p.68).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

/-- **Phase facts in the proof of Theorem F.6.27.** For odd `N`, squaring is injective on `μ_N`;
a quadratic `a − s b − s² c` vanishing on `μ_N` (`N ≥ 3`) is zero; and for odd `N` the factor
`1 − κ s² ρ²` vanishes at no more than one phase `s ∈ μ_N`. -/
theorem lemma_F_6_27_phase_facts (N : ℕ) (hN : 3 ≤ N) :
    (Odd N → ∀ s t : ℂ, s ^ N = 1 → t ^ N = 1 → s ^ 2 = t ^ 2 → s = t) ∧
    (∀ a b c : ℂ, (∀ s : ℂ, s ^ N = 1 → a - s * b - s ^ 2 * c = 0) → a = 0 ∧ b = 0 ∧ c = 0) ∧
    (Odd N → ∀ κ ρ s t : ℂ, s ^ N = 1 → t ^ N = 1 →
      1 - κ * s ^ 2 * ρ ^ 2 = 0 → 1 - κ * t ^ 2 * ρ ^ 2 = 0 → s = t) := by sorry

end FullHolant.Supplement
