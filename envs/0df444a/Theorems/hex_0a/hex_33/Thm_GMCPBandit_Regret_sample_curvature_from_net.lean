-- Prove2me | Theorems.hex_0a.hex_33.Thm_GMCPBandit_Regret_sample_curvature_from_net
-- name    : GMCPBandit.Regret.sample_curvature_from_net
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:39:56.614377+00:00
-- url     : https://prove2.me/theorems/0a3339ac-147a-5412-8f68-2fc743c8507b
-- title:
--   Uniform restricted curvature of the empirical GLM loss from a net (Lemma EC.9 / EC.4 step)
-- statement:
--   Let $(x_j,r_j)$, $j=1,\dots,n$ ($n\ge1$), be data points in $\mathbb R^d\times\mathbb R$ with $\|x_j\|_\infty\le x_{\max}$. Let $F_2:\mathbb R\times\mathbb R\to\mathbb R$ satisfy, for every $j$:
--   1. $F_2(r_j,t)\ge0$ for all $t$;
--   2. $|F_2(r_j,t_1)-F_2(r_j,t_2)|\le L|t_1-t_2|$ for $|t_1|,|t_2|\le x_{\max}b$.
--
--   Let $U\subseteq\mathbb R^d$, let $S\subseteq\{1,\dots,d\}$, and let $\mathcal N$ be a finite subset of the ball $B_b=\{\|\xi\|_1\le b\}$ such that every $\xi\in B_b$ is within $\ell_1$-distance $\eta$ of $\mathcal N$. Let $M(\xi')$, $\xi'\in\mathcal N$, be $d\times d$ matrices such that, for all $\xi'\in\mathcal N$,
--   3. every entry of $\hat H(\xi')=\frac1n\sum_j\mathbf 1\{x_j\in U\}F_2(r_j,x_j^\top\xi')\,x_jx_j^\top$ is within $\delta$ of the corresponding entry of $M(\xi')$;
--   4. $u^\top M(\xi')u\ge\kappa'\|u_S\|_1^2$ for every $u$ in the cone $\|u_{S^c}\|_1\le3\|u_S\|_1$.
--
--   Assume $x_{\max},L,\eta,\delta\ge0$. Then for every $\xi\in B_b$ and every $u$ in the cone,
--   $$\frac1n\sum_{j=1}^nF_2(r_j,x_j^\top\xi)\,(x_j^\top u)^2\ \ge\ \big(\kappa'-16\delta-16L\eta x_{\max}^3\big)\,\|u_S\|_1^2.$$
--
--   In the G-MCP-Bandit analysis $F_2=f''$, $L=\sigma_3$ by A.5, $U=U_k$, and $M(\xi')=\mathcal P_x(U_k)\Sigma_k(\xi')$, so that A.3–A.4 give $\kappa'=p^*\kappa/s$. The left side is the second derivative of the empirical loss along $u$ at an arbitrary intermediate point $\xi$. The lemma turns entrywise concentration at the finitely many points of the net into the curvature of the empirical loss uniformly over the feasible set, which is the restricted strong convexity needed in Lemma EC.9 (cf. Lemma EC.4).
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec18–ec19, proof of Lemma EC.9 (Proposition 4): restricted eigenvalue of the sample Hessian at the intermediate point; Lemma EC.4 (p. ec7, entrywise perturbation of a restricted eigenvalue bound, constant 16 from ‖u‖₁ ≤ 4‖u_S‖₁) and A.5 (p. 9, |f'''| ≤ σ₃)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Uniform restricted curvature from entrywise closeness on a net** (the deterministic step
of Lemma EC.9, combining Lemma EC.4 with the `σ₃`-Lipschitz continuity of `f''`). Let
`(x_j, r_j)`, `j < n`, be data with `‖x_j‖_∞ ≤ x_max`, `F₂(r, ·) ≥ 0` and `L`-Lipschitz on
`[−x_max b, x_max b]`. Let `N` be an `η`-net of the ball `‖ξ‖₁ ≤ b` inside the ball, and suppose
that at every `ξ' ∈ N` the restricted sample Hessian
`(1/n) ∑_j 1{x_j ∈ U} F₂(r_j, x_jᵀξ') x_j x_jᵀ` is entrywise within `δ` of a matrix `M(ξ')` with
`uᵀM(ξ')u ≥ κ' ‖u_S‖₁²` on the cone `‖u_{Sᶜ}‖₁ ≤ 3‖u_S‖₁`. Then for every `ξ` in the ball and
every `u` in the cone,
`(1/n) ∑_j F₂(r_j, x_jᵀξ)(x_jᵀu)² ≥ (κ' − 16δ − 16Lη x_max³) ‖u_S‖₁²`. -/
theorem sample_curvature_from_net {d n : ℕ} (hn : 0 < n) (D : Fin n → (Fin d → ℝ) × ℝ)
    (U : Set (Fin d → ℝ)) (F2 : ℝ → ℝ → ℝ) (S : Finset (Fin d)) (N : Finset (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (xmax b L η δ κ' : ℝ)
    (hxmax : 0 ≤ xmax) (hL : 0 ≤ L) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hx : ∀ j i, |(D j).1 i| ≤ xmax)
    (hF2 : ∀ j t, 0 ≤ F2 (D j).2 t)
    (hLip : ∀ j t₁ t₂, |t₁| ≤ xmax * b → |t₂| ≤ xmax * b →
      |F2 (D j).2 t₁ - F2 (D j).2 t₂| ≤ L * |t₁ - t₂|)
    (hN : ∀ ξ' ∈ N, l1 ξ' ≤ b)
    (hnet : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∃ ξ' ∈ N, l1 (ξ - ξ') ≤ η)
    (hdev : ∀ ξ' ∈ N, ∀ i l, |(∑ j, U.indicator (fun _ => (1 : ℝ)) (D j).1 *
        F2 (D j).2 ((D j).1 ⬝ᵥ ξ') * (D j).1 i * (D j).1 l) / n - M ξ' i l| ≤ δ)
    (hRE : ∀ ξ' ∈ N, ∀ u : Fin d → ℝ, l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      κ' * l1 (restrictTo S u) ^ 2 ≤ u ⬝ᵥ (M ξ').mulVec u) :
    ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      (κ' - 16 * δ - 16 * L * η * xmax ^ 3) * l1 (restrictTo S u) ^ 2 ≤
        (∑ j, F2 (D j).2 ((D j).1 ⬝ᵥ ξ) * ((D j).1 ⬝ᵥ u) ^ 2) / n := by sorry

end GMCPBandit.Regret
