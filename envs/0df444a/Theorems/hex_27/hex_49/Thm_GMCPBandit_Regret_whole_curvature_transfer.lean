-- Prove2me | Theorems.hex_27.hex_49.Thm_GMCPBandit_Regret_whole_curvature_transfer
-- name    : GMCPBandit.Regret.whole_curvature_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:22:11.874343+00:00
-- url     : https://prove2.me/theorems/274911bd-9eae-50f3-ba73-ac116beb77bf
-- title:
--   Curvature transfers from all rounds in $U_k$ to the whole sample, up to the bad rounds
-- statement:
--   Let $A$ be a finite set of rounds, $W\subseteq A$ a nonempty subset (the whole sample $\mathcal W_k$ of a decision), $U\subseteq\mathbb R^d$ (the optimality region $U_k$ of A.3), covariates $x_s$ with $\|x_s\|_\infty\le x_{\max}$ ($x_{\max}\ge0$), and weights $0\le c_s\le\sigma_2$ for $s\in A$ (in the application $c_s=f''(r_s\mid x_s^\top\xi)$, bounded by A.5). Let $S$ be a set of coordinates and $u$ a cone vector, $\|u_{S^c}\|_1\le3\|u_S\|_1$. Assume:
--
--   1. **(bad rounds)** every $s\in A$ with $x_s\in U$ and $s\notin W$ belongs to a set $\mathrm{Bad}$ with $|\mathrm{Bad}|\le\varepsilon|A|$;
--   2. **(curvature over all rounds)** $\displaystyle\kappa_1\|u_S\|_1^2\,|A|\le\sum_{s\in A}\mathbf 1\{x_s\in U\}\,c_s\,(x_s^\top u)^2$;
--   3. $16\sigma_2x_{\max}^2\varepsilon\le\kappa_1$.
--
--   Then
--   $$
--   \big(\kappa_1-16\sigma_2x_{\max}^2\varepsilon\big)\,\|u_S\|_1^2\ \le\ \frac1{|W|}\sum_{s\in W}c_s\,(x_s^\top u)^2.
--   $$
--
--   The whole sample $\mathcal W_k(t)$ of the G-MCP-Bandit is collected adaptively, so its Hessian cannot be compared with its expectation directly. The covariates of all rounds $s\le t$, however, are i.i.d., so condition 2 for $A=\{1,\dots,t\}$ follows from the restricted eigenvalue condition A.4 by the same concentration argument as for the random sample. When the first-level predictions are accurate and no random sample is drawn, a round with $x_s\in U_k$ plays decision $k$ and therefore lies in $\mathcal W_k(t)$. The bad rounds are the exploration rounds and the rounds with inaccurate predictions; there are $O(\log t)$ of them. The lemma then gives a restricted eigenvalue for the whole-sample loss, as Lemma EC.6 and Proposition 5 do in the paper.
--
--   **Formalization Note** The cone condition gives $\|u\|_1\le4\|u_S\|_1$, so each bad term is at most $16\sigma_2x_{\max}^2\|u_S\|_1^2$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 18, Proposition 5 (RE of the whole sample via the rounds in U_k); p. ec15, Lemma EC.6 (RE from a subsample to the whole sample); p. 8, A.3 (region U_k); p. 10, A.5 (bound σ₂ on f'')

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory

namespace GMCPBandit.Regret

/-- **Curvature of the whole-sample loss from the rounds with covariate in `U_k`** (the role of Lemma EC.6
and Proposition 5 in the analysis of `β^whole`). Let `W ⊆ A` be nonempty. Suppose every round `s ∈ A`
with `x_s ∈ U` that is not in `W` belongs to a set `Bad` with `|Bad| ≤ ε|A|`, the weights `c_s` lie in
`[0, σ₂]`, and `‖x_s‖_∞ ≤ x_max`. If the `U`-restricted quadratic form over all of `A` is at least
`κ₁‖u_S‖₁²|A|` for a cone vector `u`, then the whole-sample average is at least
`(κ₁ − 16σ₂x_max²ε)‖u_S‖₁²`. -/
theorem whole_curvature_transfer {d : ℕ} (A W Bad : Finset ℕ) (hWA : W ⊆ A) (hWne : W.Nonempty)
    (x : ℕ → Fin d → ℝ) (U : Set (Fin d → ℝ)) (c : ℕ → ℝ) (σ2 xmax : ℝ) (hxmax : 0 ≤ xmax)
    (hc0 : ∀ s ∈ A, 0 ≤ c s) (hcσ : ∀ s ∈ A, c s ≤ σ2) (hx : ∀ s ∈ A, ∀ i, |x s i| ≤ xmax)
    (hBad : ∀ s ∈ A, x s ∈ U → s ∉ W → s ∈ Bad) (S : Finset (Fin d)) (κ1 ε : ℝ)
    (hBadc : (Bad.card : ℝ) ≤ ε * A.card) (u : Fin d → ℝ)
    (hu : l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u))
    (hall : κ1 * l1 (restrictTo S u) ^ 2 * A.card ≤
      ∑ s ∈ A, U.indicator (fun _ => (1 : ℝ)) (x s) * c s * (x s ⬝ᵥ u) ^ 2)
    (hpos : 16 * σ2 * xmax ^ 2 * ε ≤ κ1) :
    (κ1 - 16 * σ2 * xmax ^ 2 * ε) * l1 (restrictTo S u) ^ 2 ≤
      (∑ s ∈ W, c s * (x s ⬝ᵥ u) ^ 2) / W.card := by sorry

end GMCPBandit.Regret
