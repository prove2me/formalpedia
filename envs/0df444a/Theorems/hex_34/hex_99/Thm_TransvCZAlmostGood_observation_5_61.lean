-- Prove2me | Theorems.hex_34.hex_99.Thm_TransvCZAlmostGood_observation_5_61
-- name    : TransvCZAlmostGood.observation_5_61
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:19.7546+00:00
-- url     : https://prove2.me/theorems/349922e0-7b62-591c-9ea3-6eb97d3eb149
-- title:
--   Section 5.3, (5.59)–(5.61) — Lagrange multipliers in $\ker(h\ast h\ast h)$ and the all-ones vector in $\ker(h\ast h\ast h\prime)$
-- statement:
--   Let $E=\{\beta_1,\dots,\beta_n\}\subseteq\mathbb F_q$ be distinct points ($q$ a power of $2$), $C=\mathrm{RS}_q(E,m)$ with Vandermonde generator $h$ (rows $(\beta_a^j)_a$, $0\le j\le m-1$), and $\lambda_a=1/\prod_{b\ne a}(\beta_a-\beta_b)$.
--   1. $\sum_a\lambda_a\beta_a^d=0$ for $0\le d\le n-2$.
--   2. If $3m-3\le n-2$, then $\lambda\in\ker(h\ast h\ast h)$: $\sum_a\beta_a^{p+q+r}\lambda_a=0$ for all $0\le p,q,r\le m-1$.
--   3. If $2m-1<n$ and the rows of $h'$ span $(C\ast C)^\perp$, then $\mathbf 1\in\ker(h\ast h\ast h')$.
--
--   These vectors give the cycles $x_i$ of (5.63) whose pairing (5.65) with the cup product of the $\alpha^{(j)}$ is nonzero.
--
--   Differences from the source:
--   - encoding: 0 ≤ d ≤ n − 2, 3m − 3 ≤ n − 2, 2m − 1 < n (integers) → d + 2 ≤ n, 3m ≤ n + 1, 2m < n + 1 (naturals); reason: equivalent; avoids truncated subtraction
--   - encoding: λ ∈ ker(h∗h∗h), 1 ∈ ker(h∗h∗h′) (Khatri–Rao products) → the coordinate identities Σ_a β_a^i β_a^j β_a^k λ_a = 0 and Σ_a β_a^i β_a^j h′_{l,a} = 0; reason: row-by-row form of the kernel conditions (5.60)
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Section 5.3, eqs. (5.59)–(5.61), p. 40

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

/-- Section 5.3, observation (5.59)–(5.61): for distinct evaluation points `β_1, …, β_n` and the
Lagrange multipliers `λ_a = 1/Π_{b≠a}(β_a - β_b)`, `Σ_a λ_a β_a^d = 0` for `0 ≤ d ≤ n - 2`; hence if
`3m - 3 ≤ n - 2` then `λ ∈ ker(h ∗ h ∗ h)` for the Vandermonde generator `h` of `C = RS_q(E, m)`; and
if `2m - 1 < n` and the rows of `h'` span `(C ∗ C)^⊥`, then the all-ones vector lies in
`ker(h ∗ h ∗ h')`. -/
theorem observation_5_61 {F : Type} [Field F] [Fintype F] [CharP F 2] (n m : ℕ) (β : Fin n → F)
    (hβ : Function.Injective β) (lam : Fin n → F)
    (hlam : ∀ a, lam a = (∏ b ∈ Finset.univ.erase a, (β a - β b))⁻¹) :
    (∀ d : ℕ, d + 2 ≤ n → ∑ a, lam a * β a ^ d = 0) ∧
    (3 * m ≤ n + 1 → ∀ i j k : Fin m,
      ∑ a, β a ^ (i : ℕ) * β a ^ (j : ℕ) * β a ^ (k : ℕ) * lam a = 0) ∧
    (2 * m < n + 1 → ∀ (s : ℕ) (h' : Matrix (Fin s) (Fin n) F),
      Submodule.span F (Set.range h') = GoodQLTC.dualCode (schur (rsCode β m) (rsCode β m)) →
      ∀ (i j : Fin m) (l : Fin s), ∑ a, β a ^ (i : ℕ) * β a ^ (j : ℕ) * h' l a * 1 = 0) := by sorry

end TransvCZAlmostGood
