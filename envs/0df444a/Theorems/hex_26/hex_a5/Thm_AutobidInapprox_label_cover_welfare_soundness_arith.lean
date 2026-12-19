-- Prove2me | Theorems.hex_26.hex_a5.Thm_AutobidInapprox_label_cover_welfare_soundness_arith
-- name    : AutobidInapprox.label_cover_welfare_soundness_arith
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:25:34.23848+00:00
-- url     : https://prove2.me/theorems/26a5f064-3bcf-50c3-8430-130d14d5812e
-- title:
--   Welfare soundness arithmetic of Theorems 3.14 and 3.19: $\mathrm{LWel}\le 3\delta|E|+\gamma|E|+(1+\varepsilon)|E|$
-- statement:
--   This is the parameter arithmetic behind the soundness halves of Theorem 3.14 (welfare, no reserves; bound (9)) and Theorem 3.19 (welfare under reserve prices set to $\gamma$-approximate signals).
--
--   Let $\delta>0$, $\varepsilon>0$ and $\gamma\in\mathbb R$, and let $|V|,|E|,|\Sigma|\in\mathbb N$ be the numbers of vertices, edges and labels of the label cover instance. Set
--   $$M=\frac{1+\varepsilon}{\delta},$$
--   let $K\in\mathbb R$, and let $\eta$ satisfy condition (14):
--   $$\eta\bigl(|V|(|\Sigma|M+K)+5|E||\Sigma|\bigr)\le\delta|E| .$$
--   Let $S$ be the number of edges $e$ with $\bigvee_{\sigma\in\Sigma}(m_{e,\sigma}=M)$, and assume $S\le\delta|E|$. Then
--   $$\eta\bigl(|V|(|\Sigma|M+K)+5|E||\Sigma|\bigr)+(1+\varepsilon)|E|+S+\gamma|E|+\frac{(1+\varepsilon)|E|}{M}\ \le\ 3\delta|E|+\gamma|E|+(1+\varepsilon)|E| .$$
--
--   The left-hand side is the welfare upper bound displayed in the proof of Theorem 3.19; with $\gamma=0$ it is bound (9) behind Theorem 3.14. Against the completeness bound $\mathrm{LWel}\ge(2-\varepsilon)|E|$, it yields the factors $2/(1+\gamma+\varepsilon')$ and $2-\varepsilon'$ respectively.
--
--   The paper's final display in the proof of Theorem 3.19 reads $2\delta|E|+\gamma|E|+(1+\varepsilon)|E|$. Each of the three error terms (gadget welfare, satisfied edges, and $(1+\varepsilon)|E|/M$) can equal $\delta|E|$ under the stated parameter choice, so the correct constant is $3\delta$. This does not affect the theorem, since $\delta$ is an arbitrarily small constant.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, bound (9) before Theorem 3.14 (p. 16) and proof of Theorem 3.19 (p. 31, soundness display LWel <= eta(...) + (1+eps)|E| + sum OR + gamma|E| + |E|(1+eps)/M and the final display), with parameters M=(1+eps)/delta and (14) from Section A.2

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace AutobidInapprox

/-- **Welfare soundness arithmetic in Theorems 3.14 and 3.19** (arXiv:2602.09110v1, (9) on p. 16
and p. 31). With `M = (1+ε)/δ`, `η` obeying (14), and at most `δ|E|` satisfied edge constraints,
the welfare upper bound collapses to `3δ|E| + γ|E| + (1+ε)|E|` (`γ = 0` for Theorem 3.14). -/
theorem label_cover_welfare_soundness_arith (δ ε γ : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (nV nE s : ℕ) (M K η S : ℝ) (hM : M = (1 + ε) / δ)
    (hη : η * (nV * (s * M + K) + 5 * nE * s) ≤ δ * nE) (hS : S ≤ δ * nE) :
    η * (nV * (s * M + K) + 5 * nE * s) + (1 + ε) * nE + S + γ * nE + nE * (1 + ε) / M
      ≤ 3 * δ * nE + γ * nE + (1 + ε) * nE := by sorry

end AutobidInapprox
