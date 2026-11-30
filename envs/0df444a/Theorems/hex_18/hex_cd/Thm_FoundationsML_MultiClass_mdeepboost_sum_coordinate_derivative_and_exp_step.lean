-- Prove2me | Theorems.hex_18.hex_cd.Thm_FoundationsML_MultiClass_mdeepboost_sum_coordinate_derivative_and_exp_step
-- name    : FoundationsML.MultiClass.mdeepboost_sum_coordinate_derivative_and_exp_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:51:26.582375+00:00
-- url     : https://prove2.me/theorems/18cd5c03-057a-48b7-85cb-a80a36f42b69
-- title:
--   MDeepBoostSum: directional derivative of $F_{\rm sum}$ via $(D_t,S_t,\epsilon_{t,k})$ and the exponential-loss step size
-- statement:
--   This theorem gives the coordinate-descent quantities of the MDeepBoostSum algorithm of Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014, Section 3.3 and Figure 1).
--
--   **Setting.** Let $S=((x_1,y_1),\dots,(x_m,y_m))$ be a sample with labels in a finite set $\mathcal Y$ of at least two classes. Let $h_1,\dots,h_N:\mathcal X\times\mathcal Y\to\mathbb R$ be base functions and $\Lambda\in\mathbb R^N$. Write $h_j(x_i,y_i,y)=h_j(x_i,y_i)-h_j(x_i,y)$ and $f_\alpha(x_i,y_i,y)=\sum_j\alpha_jh_j(x_i,y_i,y)$. The objective is
--   $$
--   F_{\rm sum}(\alpha)=\frac1m\sum_{i=1}^m\sum_{y\ne y_i}\Phi\big(1-f_\alpha(x_i,y_i,y)\big)+\sum_{j=1}^N\Lambda_j\alpha_j,
--   $$
--   where $\Phi$ is differentiable with derivative $\Phi'$. At the current point $\alpha$, the algorithm uses the normalizer, the distribution over pairs $(i,y)$ with $y\ne y_i$, and the weighted error of $h_k$:
--   $$
--   S=\sum_{i=1}^m\sum_{y\ne y_i}\Phi'\big(1-f_\alpha(x_i,y_i,y)\big),\qquad D(i,y)=\frac{\Phi'(1-f_\alpha(x_i,y_i,y))}{S},\qquad \epsilon_k=\frac12\Big(1-\mathbb E_{(i,y)\sim D}\big[h_k(x_i,y_i,y)\big]\Big).
--   $$
--
--   **Statement.** Let $e_k$ be the $k$-th unit vector.
--
--   1. The directional derivative of $F_{\rm sum}$ along $e_k$ at $\alpha$ is
--   $$F_{\rm sum}'(\alpha,e_k)=-\frac1m\sum_{i=1}^m\sum_{y\ne y_i}\Phi'\big(1-f_\alpha(x_i,y_i,y)\big)\,h_k(x_i,y_i,y)+\Lambda_k.$$
--   2. If $S\ne0$, this equals $\displaystyle\frac{S}{m}\,(2\epsilon_k-1)+\Lambda_k$. This is the quantity that line 5 of Figure 1 minimizes in $k$.
--   3. (Exponential loss.) Let $\Phi=\exp$, $m\ge1$, every difference $h_k(x_i,y_i,y)$ with $y\ne y_i$ be $\pm1$, and $0<\epsilon_k<1$. Then the step size of line 8,
--   $$\eta=\log\Big[-\frac{\Lambda_km}{2\epsilon_kS}+\sqrt{\Big(\frac{\Lambda_km}{2\epsilon_kS}\Big)^2+\frac{1-\epsilon_k}{\epsilon_k}}\Big],$$
--   minimizes $\eta'\mapsto F_{\rm sum}(\alpha+\eta'e_k)$ over all $\eta'\in\mathbb R$.
--
--   Parts 1 and 2 show that steepest coordinate descent on $F_{\rm sum}$ selects the base function with the smallest regularized weighted error. Part 3 is the closed-form line search, the unconstrained step that lines 6–7 of Figure 1 then project onto $\alpha\ge0$.
--
--   **Formalization Note.** The derivative is stated as `HasDerivAt` of $\eta\mapsto F_{\rm sum}(\alpha+\eta e_k)$ at $\eta=0$. Part 3 is the case of $\pm1$-valued differences, in which the line search is exact.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 3.3: distribution D_t and normalizer S_t, weighted error Eq. (12), and Figure 1 (MDeepBoostSum pseudocode), lines 5-8 (step size eta_t for the exponential loss)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem mdeepboost_sum_coordinate_derivative_and_exp_step {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {m N : ℕ}
    (x : Fin m → X) (y : Fin m → L) (h : Fin N → X → L → ℝ) (Λ : Fin N → ℝ)
    (Φ Φ' : ℝ → ℝ) (hΦ' : ∀ u, HasDerivAt Φ (Φ' u) u) (α : Fin N → ℝ) (k : Fin N) :
    let g : (Fin N → ℝ) → Fin m → L → ℝ := fun α i l => ∑ j, α j * (h j (x i) (y i) - h j (x i) l)
    let Fsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      ∑ l ∈ univ.erase (y i), Φ (1 - g α i l)) + ∑ j, Λ j * α j
    let S : ℝ := ∑ i, ∑ l ∈ univ.erase (y i), Φ' (1 - g α i l)
    let D : Fin m → L → ℝ := fun i l => Φ' (1 - g α i l) / S
    let ε : ℝ := (1 / 2) * (1 - ∑ i, ∑ l ∈ univ.erase (y i), D i l * (h k (x i) (y i) - h k (x i) l))
    HasDerivAt (fun η : ℝ => Fsum (α + η • Pi.single k 1))
      (-(1 / m) * (∑ i, ∑ l ∈ univ.erase (y i),
        Φ' (1 - g α i l) * (h k (x i) (y i) - h k (x i) l)) + Λ k) 0 ∧
    (S ≠ 0 → -(1 / m) * (∑ i, ∑ l ∈ univ.erase (y i),
        Φ' (1 - g α i l) * (h k (x i) (y i) - h k (x i) l)) + Λ k = S / m * (2 * ε - 1) + Λ k) ∧
    (Φ = Real.exp → Φ' = Real.exp → 0 < m →
      (∀ i, ∀ l ∈ univ.erase (y i), h k (x i) (y i) - h k (x i) l = 1 ∨
        h k (x i) (y i) - h k (x i) l = -1) → 0 < ε → ε < 1 →
      let η : ℝ := Real.log (-(Λ k * m / (2 * ε * S)) +
        Real.sqrt ((Λ k * m / (2 * ε * S)) ^ 2 + (1 - ε) / ε))
      ∀ η' : ℝ, Fsum (α + η • Pi.single k 1) ≤ Fsum (α + η' • Pi.single k 1)) := by sorry

end FoundationsML.MultiClass
