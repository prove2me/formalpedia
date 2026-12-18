-- Prove2me | Theorems.hex_24.hex_9d.Thm_ProperEqExtensive_CLF_fixed_point_solves
-- name    : ProperEqExtensive.CLF.fixed_point_solves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:40:44.476669+00:00
-- url     : https://prove2.me/theorems/249da2ae-a0b2-5e7e-a9e0-004079fc7bf7
-- title:
--   Conditional linear feasibility as a piecewise-linear fixed point (CLF gate core)
-- statement:
--   Let $A \in \mathbb R^{m\times n}$ with rows $a_1,\dots,a_m$, let $b, h \in \mathbb R^m$ and $R \ge 0$, and consider the conditional linear feasibility system (7):
--
--   $$
--   \text{find } x \in [-R,R]^n \text{ such that } a_i^\top x \le b_i \text{ for every } i \text{ with } h_i > 0.
--   $$
--
--   Define the map $G : \mathbb R^n \to [-R,R]^n$ by
--
--   $$
--   G(x) = \Pi_{[-R,R]^n}\Big(x - \sum_{i=1}^m \min\big([h_i]^+,\ [a_i^\top x - b_i]^+\big)\, a_i\Big),
--   $$
--
--   where $[t]^+ = \max(t,0)$ and $\Pi$ clamps each coordinate to $[-R,R]$. If system (7) is feasible, then every fixed point $x = G(x)$ is a solution of (7).
--
--   The map $G$ uses only $+$, $-$, $\max$, $\min$ and multiplication by the constant entries of $A$, so it is piecewise linear in $(x,b,h)$. This is the role of the CLF gates of Theorem 5.2: they let a fixed-point circuit (for FIXP or PPAD) output a solution of a conditionally enforced linear system whose activation pattern $h$ is computed from the rest of the circuit, as in Lemma 5.4.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 5.1 and Theorem 5.2 (Filos-Ratsikas et al. 2021), p. 13 (PDF p. 15), system (7); here with an elementary projected-step construction

import Mathlib

namespace ProperEqExtensive.CLF

theorem fixed_point_solves {m n : ℕ} (A : Fin m → Fin n → ℝ) (b h : Fin m → ℝ) (R : ℝ)
    (hfeas : ∃ y : Fin n → ℝ, (∀ k, |y k| ≤ R) ∧ ∀ i, 0 < h i → ∑ k, A i k * y k ≤ b i)
    (x : Fin n → ℝ)
    (hx : ∀ k, x k = max (-R) (min R (x k -
      ∑ i, min (max (h i) 0) (max (∑ l, A i l * x l - b i) 0) * A i k))) :
    (∀ k, |x k| ≤ R) ∧ ∀ i, 0 < h i → ∑ k, A i k * x k ≤ b i := by sorry

end ProperEqExtensive.CLF
