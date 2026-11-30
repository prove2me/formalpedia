-- Prove2me | Theorems.hex_05.hex_56.Thm_FoundationsML_MultiClass_deep_boosting_surrogate_objective_inequalities
-- name    : FoundationsML.MultiClass.deep_boosting_surrogate_objective_inequalities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:28:08.263145+00:00
-- url     : https://prove2.me/theorems/0556d999-fbd3-58ca-894a-232d54faa93d
-- title:
--   Surrogate objectives of multi-class DeepBoost: $F_{\max}\le F_{\rm sum},F_{\rm maxsum},F_{\rm compsum}$ (Kuznetsov–Mohri–Syed, Eqs. (5)–(9))
-- statement:
--   This collects the elementary relations between the convex surrogate objectives of multi-class DeepBoost (Kuznetsov, Mohri and Syed, *Multi-Class Deep Boosting*, NIPS 2014, Sections 3.1–3.2).
--
--   **Setting.** Let $S=((x_1,y_1),\dots,(x_m,y_m))$ be a sample with labels in a finite set $\mathcal Y$ of at least two classes, let $h_1,\dots,h_N:\mathcal X\times\mathcal Y\to\mathbb R$ be base scoring functions, and let $\Lambda_1,\dots,\Lambda_N\in\mathbb R$. For $\alpha\in\mathbb R^N$ put
--   $$
--   h_j(x_i,y_i,y)=h_j(x_i,y_i)-h_j(x_i,y),\qquad g_\alpha(i,y)=\sum_{j=1}^N\alpha_jh_j(x_i,y_i,y),
--   $$
--   let $\rho_{f}(x_i,y_i)=f(x_i,y_i)-\max_{y\ne y_i}f(x_i,y)$ be the margin of $f=\sum_j\alpha_jh_j$, and let $\rho_{h_j}(x_i,y_i)=\min_{y\ne y_i}h_j(x_i,y_i,y)$ be the margin of $h_j$. Let $\Phi:\mathbb R\to\mathbb R$ be non-decreasing with $\Phi(-u)\ge 1_{u\le0}$ for all $u$. The objectives are
--   $$
--   \begin{aligned}
--   F_{\max}(\alpha)&=\frac1m\sum_{i=1}^m\max_{y\ne y_i}\Phi\big(1-g_\alpha(i,y)\big)+\sum_j\Lambda_j\alpha_j,\\
--   F_{\rm sum}(\alpha)&=\frac1m\sum_{i=1}^m\sum_{y\ne y_i}\Phi\big(1-g_\alpha(i,y)\big)+\sum_j\Lambda_j\alpha_j,\\
--   F_{\rm maxsum}(\alpha)&=\frac1m\sum_{i=1}^m\Phi\Big(1-\sum_j\alpha_j\rho_{h_j}(x_i,y_i)\Big)+\sum_j\Lambda_j\alpha_j.
--   \end{aligned}
--   $$
--
--   **Statement.**
--
--   1. (Max reformulation.) $\Phi(1-\rho_f(x_i,y_i))=\max_{y\ne y_i}\Phi(1-g_\alpha(i,y))$ for every $\alpha$ and $i$.
--   2. (Upper bound on the margin loss.) $\displaystyle\frac1m\sum_{i=1}^m1_{\rho_f(x_i,y_i)\le1}+\sum_j\Lambda_j\alpha_j\le F_{\max}(\alpha)$.
--   3. (Convexity.) If $\Phi$ is convex, then $F_{\max}$ is convex on $\mathbb R^N$.
--   4. $F_{\max}(\alpha)\le F_{\rm sum}(\alpha)$ for all $\alpha$.
--   5. $F_{\max}(\alpha)\le F_{\rm maxsum}(\alpha)$ for all $\alpha\ge0$.
--   6. (Compsum bound.) If $\Phi=\Phi_1\circ\Phi_2$ with $\Phi_1$ non-decreasing and $\Phi_2\ge0$, then
--   $$F_{\max}(\alpha)\le F_{\rm compsum}(\alpha)=\frac1m\sum_{i=1}^m\Phi_1\Big(\sum_{y\ne y_i}\Phi_2\big(1-g_\alpha(i,y)\big)\Big)+\sum_j\Lambda_j\alpha_j.$$
--   7. (Binary case.) If $|\mathcal Y|=2$, then $F_{\max}=F_{\rm sum}=F_{\rm maxsum}$.
--
--   These facts justify replacing the non-convex empirical margin loss in problem (4) of the paper by any of the convex, and in the last three cases differentiable, objectives (6)–(9) that the MDeepBoost algorithms minimize.
--
--   **Formalization Note.** The paper requires $\Phi_1$ to be non-increasing for (9). The displayed chain $\max_y\Phi_1(\Phi_2(\cdot))=\Phi_1(\max_y\Phi_2(\cdot))\le\Phi_1(\sum_y\Phi_2(\cdot))$, and the paper's example $\Phi_1(u)=\log(1+u)$, need $\Phi_1$ non-decreasing, which is what is assumed here. Nonnegativity of $\Phi$ follows from $\Phi(-u)\ge1_{u\le0}$, and the label maxima and minima are `Finset.sup'`/`Finset.inf'` over $\mathcal Y\setminus\{y_i\}$.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 3.1 (problems (4)-(5), the max reformulation and Eq. (6), convexity of F_max) and Section 3.2 (Eqs. (7)-(9), sub-additivity of max, the compsum bound, and the binary-case remark referring to Appendix D)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem deep_boosting_surrogate_objective_inequalities {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {m N : ℕ}
    (x : Fin m → X) (y : Fin m → L) (h : Fin N → X → L → ℝ) (Λ : Fin N → ℝ)
    (Φ : ℝ → ℝ) (hΦm : Monotone Φ) (hΦ : ∀ u, (if u ≤ 0 then (1 : ℝ) else 0) ≤ Φ (-u)) :
    let g : (Fin N → ℝ) → Fin m → L → ℝ := fun α i l => ∑ j, α j * (h j (x i) (y i) - h j (x i) l)
    let ρf : (Fin N → ℝ) → Fin m → ℝ := fun α i => ∑ j, α j * h j (x i) (y i) -
      (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty (fun l => ∑ j, α j * h j (x i) l)
    let ρh : Fin N → Fin m → ℝ := fun j i =>
      (univ.erase (y i)).inf' univ_nontrivial.erase_nonempty (fun l => h j (x i) (y i) - h j (x i) l)
    let Fmax : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty (fun l => Φ (1 - g α i l))) + ∑ j, Λ j * α j
    let Fsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      ∑ l ∈ univ.erase (y i), Φ (1 - g α i l)) + ∑ j, Λ j * α j
    let Fmaxsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      Φ (1 - ∑ j, α j * ρh j i)) + ∑ j, Λ j * α j
    (∀ α i, Φ (1 - ρf α i) =
      (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty (fun l => Φ (1 - g α i l))) ∧
    (∀ α, (1 / m) * ((univ.filter fun i => ρf α i ≤ 1).card : ℝ) + ∑ j, Λ j * α j ≤ Fmax α) ∧
    (ConvexOn ℝ Set.univ Φ → ConvexOn ℝ Set.univ Fmax) ∧
    (∀ α, Fmax α ≤ Fsum α) ∧
    (∀ α, (∀ j, 0 ≤ α j) → Fmax α ≤ Fmaxsum α) ∧
    (∀ Φ₁ Φ₂ : ℝ → ℝ, Monotone Φ₁ → (∀ u, 0 ≤ Φ₂ u) → (∀ u, Φ u = Φ₁ (Φ₂ u)) →
      ∀ α, Fmax α ≤ (1 / m) * (∑ i, Φ₁ (∑ l ∈ univ.erase (y i), Φ₂ (1 - g α i l))) + ∑ j, Λ j * α j) ∧
    (Fintype.card L = 2 → ∀ α, Fmax α = Fsum α ∧ Fmax α = Fmaxsum α) := by sorry

end FoundationsML.MultiClass
