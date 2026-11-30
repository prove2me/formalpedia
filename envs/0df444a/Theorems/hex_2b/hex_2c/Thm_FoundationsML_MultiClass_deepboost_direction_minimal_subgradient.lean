-- Prove2me | Theorems.hex_2b.hex_2c.Thm_FoundationsML_MultiClass_deepboost_direction_minimal_subgradient
-- name    : FoundationsML.MultiClass.deepboost_direction_minimal_subgradient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:32:46.590206+00:00
-- url     : https://prove2.me/theorems/2b2cd9d0-310f-5983-a397-3eb48ec09f31
-- title:
--   DeepBoost direction rule (Figure 2, lines 4–10): $d_j$ is the scaled minimal-norm subgradient of the $\ell_1$-penalized objective
-- statement:
--   This theorem explains the direction-selection rule of the DeepBoost algorithm of Cortes, Mohri and Syed (*Deep Boosting*, ICML 2014, Figure 2, lines 4–10). DeepBoost is the binary algorithm that Kuznetsov, Mohri and Syed extend to multi-class DeepBoost. The quantities $d_j$ computed there are, up to a positive factor, the subgradients of minimal norm of the $\ell_1$-penalized objective along each coordinate.
--
--   **Setting.** Let $(x_1,y_1),\dots,(x_m,y_m)$ be a sample with real labels, let $h_1,\dots,h_N:\mathcal X\to\mathbb R$ be base hypotheses, and let $\Lambda_1,\dots,\Lambda_N$ be penalties. Let $\Phi$ be differentiable with derivative $\Phi'$. The objective (4) is
--   $$
--   F(\alpha)=\frac1m\sum_{i=1}^m\Phi\big(1-y_if_\alpha(x_i)\big)+\sum_{l=1}^N\Lambda_l|\alpha_l|,\qquad f_\alpha=\sum_l\alpha_lh_l .
--   $$
--   At the current point $\alpha$ and a coordinate $j$, let $S=\sum_i\Phi'(1-y_if_\alpha(x_i))$, $D(i)=\Phi'(1-y_if_\alpha(x_i))/S$ (Eq. (5)), and $\epsilon_j=\frac12\big(1-\mathbb E_{i\sim D}[y_ih_j(x_i)]\big)$ (Eq. (6)). Let
--   $$
--   G_j=-\frac1m\sum_{i=1}^m\Phi'\big(1-y_if_\alpha(x_i)\big)\,y_ih_j(x_i)
--   $$
--   be the derivative of the smooth part. Let $D_j^+=G_j+\Lambda_js^+$ and $D_j^-=G_j+\Lambda_js^-$, where $s^+=1$ if $\alpha_j\ge0$ and $-1$ otherwise, and $s^-=1$ if $\alpha_j>0$ and $-1$ otherwise. Finally, write $c_j=\Lambda_jm/(2S)$ and define $d_j$ as in lines 5–9 of Figure 2:
--   $$
--   d_j=\begin{cases}(\epsilon_j-\tfrac12)+\operatorname{sgn}(\alpha_j)\,c_j,&\alpha_j\ne0,\\ 0,&\alpha_j=0,\ |\epsilon_j-\tfrac12|\le c_j,\\ (\epsilon_j-\tfrac12)-\operatorname{sgn}(\epsilon_j-\tfrac12)\,c_j,&\text{otherwise.}\end{cases}
--   $$
--
--   **Statement.**
--
--   1. $D_j^+$ is the right derivative and $D_j^-$ the left derivative of $\eta\mapsto F(\alpha+\eta e_j)$ at $\eta=0$.
--   2. If $m\ge1$, $S>0$ and $\Lambda_j\ge0$, then
--   $$\frac{2S}{m}\,d_j=\max\big(D_j^-,\min(D_j^+,0)\big),$$
--   the element of the subdifferential $[D_j^-,D_j^+]$ closest to $0$.
--   3. If $\Lambda_j\ge0$, then $\max\big(0,-D_j^+,D_j^-\big)=\big|\max(D_j^-,\min(D_j^+,0))\big|$, the steepest rate of decrease of $F$ along $\pm e_j$.
--
--   Hence the rule $k=\operatorname{argmax}_j|d_j|$ of line 10 selects the coordinate of steepest descent of the nonsmooth objective (4).
--
--   **Formalization Note.** The one-sided derivatives are `HasDerivWithinAt` on `Set.Ici 0` and `Set.Iic 0`, and $\operatorname{sgn}$ is `Real.sign`.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 3.1, objective (4), distribution (5), weighted error (6), and Figure 2 (DeepBoost pseudocode), lines 4-10 (direction d_j and k = argmax |d_j|); the binary algorithm extended by Kuznetsov-Mohri-Syed, Multi-Class Deep Boosting, NIPS 2014

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem deepboost_direction_minimal_subgradient {X : Type*} {m N : ℕ}
    (x : Fin m → X) (y : Fin m → ℝ) (h : Fin N → X → ℝ) (Λ : Fin N → ℝ)
    (Φ Φ' : ℝ → ℝ) (hΦ' : ∀ u, HasDerivAt Φ (Φ' u) u) (α : Fin N → ℝ) (j : Fin N) :
    let f : (Fin N → ℝ) → Fin m → ℝ := fun α i => ∑ l, α l * h l (x i)
    let F : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i, Φ (1 - y i * f α i)) +
      ∑ l, Λ l * |α l|
    let S : ℝ := ∑ i, Φ' (1 - y i * f α i)
    let D : Fin m → ℝ := fun i => Φ' (1 - y i * f α i) / S
    let ε : ℝ := (1 / 2) * (1 - ∑ i, D i * (y i * h j (x i)))
    let G : ℝ := -(1 / m) * ∑ i, Φ' (1 - y i * f α i) * (y i * h j (x i))
    let Dp : ℝ := G + Λ j * (if 0 ≤ α j then 1 else -1)
    let Dm : ℝ := G + Λ j * (if 0 < α j then 1 else -1)
    let d : ℝ := if α j ≠ 0 then (ε - 1 / 2) + Real.sign (α j) * (Λ j * m / (2 * S))
      else if |ε - 1 / 2| ≤ Λ j * m / (2 * S) then 0
      else (ε - 1 / 2) - Real.sign (ε - 1 / 2) * (Λ j * m / (2 * S))
    HasDerivWithinAt (fun η : ℝ => F (α + η • Pi.single j 1)) Dp (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun η : ℝ => F (α + η • Pi.single j 1)) Dm (Set.Iic 0) 0 ∧
    (0 < m → 0 < S → 0 ≤ Λ j → 2 * S / m * d = max Dm (min Dp 0)) ∧
    (0 ≤ Λ j → max 0 (max (-Dp) Dm) = |max Dm (min Dp 0)|) := by sorry

end FoundationsML.MultiClass
