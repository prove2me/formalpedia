-- Prove2me | Theorems.hex_46.hex_81.Thm_GMCPBandit_Regret_weighted_lasso_cone_error
-- name    : GMCPBandit.Regret.weighted_lasso_cone_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:49:45.297964+00:00
-- url     : https://prove2.me/theorems/46811c18-0758-591c-8b6f-a1caa91a7408
-- title:
--   Weighted Lasso (3): cone condition and $\ell_1$ error $4(\lambda_{\max}+\gamma)/c$ (deterministic)
-- statement:
--   This is the weighted version of the deterministic Lasso argument used in the proof of Lemma EC.7, for the weighted Lasso problem (3).
--
--   Let $S\subseteq\{1,\dots,d\}$ and let $\beta^*\in\mathbb R^d$ vanish outside $S$. Let $L:\mathbb R^d\to\mathbb R$ be a loss and $w\in\mathbb R^d$ nonnegative weights with
--   $$w_j\le\lambda_{\max}\ (j\in S),\qquad w_j\ge\lambda_{\min}\ (j\notin S),$$
--   and let $\gamma,\lambda_{\max}\ge0$ with $\gamma<\lambda_{\min}$ and $\lambda_{\max}+\gamma\le3(\lambda_{\min}-\gamma)$. Let $\hat\beta$ satisfy
--   $$L(\hat\beta)+\sum_jw_j|\hat\beta_j|\le L(\beta^*)+\sum_jw_j|\beta^*_j| ,$$
--   put $u=\hat\beta-\beta^*$, and let $G\in\mathbb R^d$ satisfy
--   1. $G^\top u\le L(\hat\beta)-L(\beta^*)$ and $\|G\|_\infty\le\gamma$;
--   2. if $\|u_{S^c}\|_1\le3\|u_S\|_1$, then $L(\hat\beta)-L(\beta^*)-G^\top u\ge c\|u_S\|_1^2$, where $c>0$.
--
--   Then
--   $$\|u_{S^c}\|_1\le3\|u_S\|_1,\qquad\|u_S\|_1\le\frac{\lambda_{\max}+\gamma}{c},\qquad\|u\|_1\le\frac{4(\lambda_{\max}+\gamma)}{c}.$$
--
--   With $w\equiv\lambda$ and $\gamma=\lambda/2$ this recovers (EC.94) and a sharper form of (EC.99). The weighted form is what the second step of the 2-step weighted Lasso needs, whose weights are MCP derivatives.
--
--   **Formalization Note** $u_S$ is `restrictTo S u` and $\|\cdot\|_1$ is `l1`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 11, weighted Lasso problem (3); pp. ec14–ec15, proof of Lemma EC.7, (EC.88)–(EC.99) (argument generalized to weights)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Weighted Lasso, deterministic error bound** (Eq. (3), p. 11; the argument of (EC.88)–(EC.99),
pp. ec14–ec15, with weights). Weights `0 ≤ wⱼ ≤ λ_max` on `S ⊇ supp β*` and `wⱼ ≥ λ_min` off `S`,
a subgradient `G` of `L` at `β*` with `‖G‖_∞ ≤ γ < λ_min`, `λ_max + γ ≤ 3(λ_min − γ)`, and a
curvature bound `c‖u_S‖₁²` on the cone give the cone condition, `‖u_S‖₁ ≤ (λ_max+γ)/c` and
`‖u‖₁ ≤ 4(λ_max+γ)/c` for `u = β̂ − β*`. -/
theorem weighted_lasso_cone_error {d : ℕ} (S : Finset (Fin d)) (L : (Fin d → ℝ) → ℝ)
    (G w βs βh : Fin d → ℝ) (lmax lmin γ c : ℝ) (hc : 0 < c)
    (hsupp : ∀ j, j ∉ S → βs j = 0)
    (hw0 : ∀ j, 0 ≤ w j) (hwS : ∀ j ∈ S, w j ≤ lmax) (hwSc : ∀ j, j ∉ S → lmin ≤ w j)
    (hγ0 : 0 ≤ γ) (hlmax : 0 ≤ lmax) (hγ : γ < lmin) (hratio : lmax + γ ≤ 3 * (lmin - γ))
    (hopt : L βh + ∑ j, w j * |βh j| ≤ L βs + ∑ j, w j * |βs j|)
    (hconv : G ⬝ᵥ (βh - βs) ≤ L βh - L βs)
    (hgrad : ∀ j, |G j| ≤ γ)
    (hcurv : l1 (restrictTo Sᶜ (βh - βs)) ≤ 3 * l1 (restrictTo S (βh - βs)) →
      c * l1 (restrictTo S (βh - βs)) ^ 2 ≤ L βh - L βs - G ⬝ᵥ (βh - βs)) :
    l1 (restrictTo Sᶜ (βh - βs)) ≤ 3 * l1 (restrictTo S (βh - βs)) ∧
      l1 (restrictTo S (βh - βs)) ≤ (lmax + γ) / c ∧
      l1 (βh - βs) ≤ 4 * (lmax + γ) / c := by sorry

end GMCPBandit.Regret
