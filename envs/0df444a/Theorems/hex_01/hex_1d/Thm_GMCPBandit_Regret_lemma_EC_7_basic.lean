-- Prove2me | Theorems.hex_01.hex_1d.Thm_GMCPBandit_Regret_lemma_EC_7_basic
-- name    : GMCPBandit.Regret.lemma_EC_7_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:38:54.76913+00:00
-- url     : https://prove2.me/theorems/011dc230-6d98-583a-85c5-799f5ed4fe2d
-- title:
--   Lemma EC.7, deterministic core (EC.88)–(EC.99): Lasso cone condition and $\ell_1$ error $24\lambda/c$
-- statement:
--   This is the deterministic part of the proof of Lemma EC.7: the classical cone condition and $\ell_1$ error bound for a Lasso estimate.
--
--   Let $S\subseteq\{1,\dots,d\}$ and let $\beta^{*}\in\mathbb R^d$ vanish outside $S$. Let $L:\mathbb R^d\to\mathbb R$ be a loss, $\lambda>0$, $c>0$, and let $\hat\beta$ satisfy the Lasso comparison inequality
--   $$L(\hat\beta)+\lambda\|\hat\beta\|_1\le L(\beta^{*})+\lambda\|\beta^{*}\|_1 .$$
--   Write $u=\hat\beta-\beta^{*}$, and let $G\in\mathbb R^d$ satisfy
--   1. $G^\top u\le L(\hat\beta)-L(\beta^{*})$ (as for a gradient of a convex $L$ at $\beta^*$);
--   2. $\|G\|_\infty\le\lambda/2$ (the event $E_0$);
--   3. if $\|u_{S^c}\|_1\le3\|u_S\|_1$, then $L(\hat\beta)-L(\beta^{*})-G^\top u\ge c\,\|u_S\|_1^2$.
--
--   Then
--   $$\|u_{S^c}\|_1\le 3\|u_S\|_1,\qquad \|u_S\|_1\le\frac{6\lambda}{c},\qquad \|\hat\beta-\beta^{*}\|_1\le\frac{24\lambda}{c}.$$
--
--   In the paper $G=\nabla L(\beta^{\mathrm{true}})$ and $c=|\mathcal A|\kappa/(4ns)$ comes from the restricted eigenvalue condition on the partially i.i.d. sample, which gives the bound $\|\beta^{\mathrm{lasso}}-\beta^{\mathrm{true}}\|_1\le 96ns\lambda/(|\mathcal A|\kappa)$ of (EC.99). The lemma is the deterministic step that turns the probabilistic events of Lemma EC.7 into an estimation bound.
--
--   **Formalization Note** The loss, the subgradient and the curvature constant are abstract; the restricted vector $u_S$ is `restrictTo S u` and $\|\cdot\|_1$ is `l1`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec14–ec15, proof of Lemma EC.7, displays (EC.88)–(EC.99)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Deterministic core of Lemma EC.7** (pp. ec14–ec15, displays (EC.88)–(EC.99)). Let `S` contain
the support of `β*` (`β*_j = 0` for `j ∉ S`), let `β̂` satisfy the Lasso comparison
`L(β̂) + λ‖β̂‖₁ ≤ L(β*) + λ‖β*‖₁` (EC.88), let `G` be a subgradient of `L` at `β*`
(`Gᵀ(β̂ − β*) ≤ L(β̂) − L(β*)`, EC.89), and assume the event `E₀`: `‖G‖_∞ ≤ λ/2` (EC.91). Then
`u = β̂ − β*` lies in the cone `‖u_{Sᶜ}‖₁ ≤ 3‖u_S‖₁` (EC.94). If moreover the second-order term
satisfies `L(β̂) − L(β*) − Gᵀu ≥ c‖u_S‖₁²` on that cone (EC.95–EC.96, with `c = |A|κ/(4ns)` in the
paper), then `‖u_S‖₁ ≤ 6λ/c` and `‖u‖₁ ≤ 24λ/c` (EC.98–EC.99; `= 96nsλ/(|A|κ)` for that `c`). -/
theorem lemma_EC_7_basic {d : ℕ} (S : Finset (Fin d)) (L : (Fin d → ℝ) → ℝ)
    (G βs βh : Fin d → ℝ) (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    (hsupp : ∀ j, j ∉ S → βs j = 0)
    (hopt : L βh + lam * l1 βh ≤ L βs + lam * l1 βs)
    (hconv : G ⬝ᵥ (βh - βs) ≤ L βh - L βs)
    (hgrad : ∀ j, |G j| ≤ lam / 2)
    (hcurv : l1 (restrictTo Sᶜ (βh - βs)) ≤ 3 * l1 (restrictTo S (βh - βs)) →
      c * l1 (restrictTo S (βh - βs)) ^ 2 ≤ L βh - L βs - G ⬝ᵥ (βh - βs)) :
    l1 (restrictTo Sᶜ (βh - βs)) ≤ 3 * l1 (restrictTo S (βh - βs)) ∧
      l1 (restrictTo S (βh - βs)) ≤ 6 * lam / c ∧ l1 (βh - βs) ≤ 24 * lam / c := by sorry

end GMCPBandit.Regret
