-- Prove2me | Theorems.hex_15.hex_3d.Thm_FoundationsML_MultiClass_competition_loss_realizable_H_consistent_under_scaling
-- name    : FoundationsML.MultiClass.competition_loss_realizable_H_consistent_under_scaling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:56:34.681352+00:00
-- url     : https://prove2.me/theorems/153de16d-c52a-5fa9-908c-5618548b158d
-- title:
--   Crammer–Singer-type losses $\ell(\max_{j\ne y}s_j-s_y)$ are realizable $H$-consistent for scaling-closed $H$ (Long–Servedio, Thm 9)
-- statement:
--   This is Theorem 9 of Long and Servedio (*Consistency versus realizable $H$-consistency for multiclass classification*, ICML 2013), together with the extension stated right after its proof. Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014) use this notion of consistency for their multi-class DeepBoost losses. The theorem says that the Crammer–Singer loss, and every loss built from a monotone function of the score competition, is *realizable $H$-consistent* whenever $H$ is closed under scaling.
--
--   **Setting.**
--
--   - $\mathcal Y=\{1,\dots,k\}$ with $k\ge2$, and $P$ is a probability distribution (a *source*) on $\mathcal X\times\mathcal Y$.
--   - $H$ is a set of measurable functions $\mathcal X\to\mathbb R$, closed under scaling: $a\in H$ and $c\in\mathbb R$ imply $ca\in H$ (Definition 8).
--   - A scoring rule is a $k$-tuple $a=(a_1,\dots,a_k)\in H^k$.
--   - $\ell:\mathbb R\to\mathbb R$ is non-decreasing and nonnegative, satisfies $\ell(t)\to0$ as $t\to-\infty$, and has $\ell(0)>0$.
--
--   The loss and its risk are
--   $$
--   L(a;x,y)=\ell\Big(\max_{j\ne y}a_j(x)-a_y(x)\Big),\qquad \mathcal R(a)=\mathbb E_{(x,y)\sim P}\,L(a;x,y)\in[0,\infty].
--   $$
--   The Crammer–Singer loss $L_{CS}(y,s)=\max\{0,1-s_y+\max_{j\ne y}s_j\}$ is the case $\ell(t)=\max\{0,1+t\}$, and the logistic choice $\ell(t)=\ln(1+e^t)$ is also allowed. The classification error of $a$, counting ties against the prediction, is
--   $$
--   \mathrm{err}(a)=\Pr_{(x,y)\sim P}\big[\exists\,j\ne y:\ a_y(x)\le a_j(x)\big].
--   $$
--   It is at least the error of every classifier $g(x)\in\operatorname{argmax}_{\hat y}a_{\hat y}(x)$.
--
--   **Statement.**
--
--   1. Let the source be realizable with respect to $H$ (Definition 5): some $h\in H^k$ satisfies, for $P$-almost every $(x,y)$,
--   $$h_y(x)>h_j(x)\quad\text{for all }j\ne y.$$
--   Then:
--      - $\inf_{a\in H^k}\mathcal R(a)=0$;
--      - for every $\varepsilon>0$ there is $\delta>0$ such that every $g\in H^k$ with $\mathcal R(g)\le\inf_{a\in H^k}\mathcal R(a)+\delta$ has $\mathrm{err}(g)\le\varepsilon$.
--
--      One can take $\delta=\varepsilon\,\ell(0)$. This is realizable $H$-consistency (Definition 6).
--   2. The hypothesis $\ell(0)>0$ cannot be dropped. Take the continuous, monotone, nonnegative function $\ell(t)=\max\{0,t\}$, which tends to $0$ at $-\infty$. Take $k=2$, a one-point domain, and the source that puts all its mass on label $1$, so that the scores $h=(1,0)$ realize it. Then the all-zero scoring rule $g$ has risk $0$, but $\mathrm{err}(g)=1$, and the argmax rule that picks label $2$ always errs.
--
--   **Formalization Note.**
--
--   - $\max_{j\ne y}\ell(a_j-a_y)$ is written as a maximum over all labels with the term $j=y$ set to $0$. Since $\ell\ge0$ and $k\ge2$, this equals $\ell(\max_{j\ne y}a_j-a_y)$ by monotonicity.
--   - The risk is the extended-valued integral $\int^-$, so $\delta$-minimization is meaningful even when some members of $H^k$ have infinite risk.
--   - Labels are `Fin k`, and $\mathcal X\times\mathcal Y$ carries the product $\sigma$-algebra.
-- source:
--   Long, Servedio, Consistency versus Realizable H-Consistency for Multiclass Classification, ICML 2013, PMLR 28(3):801-809, https://proceedings.mlr.press/v28/long13.pdf, Section 2.2 Definitions 5-6 and 8, Section 3 Theorem 9 and the remark following its proof (loss l(-s_y + max_{j != y} s_j)); cited by Kuznetsov-Mohri-Syed, Multi-Class Deep Boosting, NIPS 2014, Section 3.2

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Filter Topology Finset

theorem competition_loss_realizable_H_consistent_under_scaling :
    (∀ {X : Type*} [MeasurableSpace X] {k : ℕ} (_hk : 2 ≤ k)
      (P : Measure (X × Fin k)) [IsProbabilityMeasure P]
      (H : Set (X → ℝ)) (_hHm : ∀ a ∈ H, Measurable a)
      (_hHs : ∀ a ∈ H, ∀ c : ℝ, (fun x => c * a x) ∈ H)
      (ℓ : ℝ → ℝ) (_hℓm : Monotone ℓ) (_hℓ0 : ∀ t, 0 ≤ ℓ t) (_hℓlim : Tendsto ℓ atBot (𝓝 0))
      (_hℓpos : 0 < ℓ 0),
      let L : (Fin k → X → ℝ) → X × Fin k → ℝ := fun a p =>
        univ.sup' (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) (fun j => if j = p.2 then 0 else ℓ (a j p.1 - a p.2 p.1))
      let R : (Fin k → X → ℝ) → ENNReal := fun a => ∫⁻ p, ENNReal.ofReal (L a p) ∂P
      let err : (Fin k → X → ℝ) → ENNReal := fun a =>
        P {p | ∃ j, j ≠ p.2 ∧ a p.2 p.1 ≤ a j p.1}
      (∃ h : Fin k → X → ℝ, (∀ i, h i ∈ H) ∧ ∀ᵐ p ∂P, ∀ j, j ≠ p.2 → h j p.1 < h p.2 p.1) →
        (⨅ (a : Fin k → X → ℝ) (_ : ∀ i, a i ∈ H), R a) = 0 ∧
        ∀ ε > 0, ∃ δ > 0, ∀ g : Fin k → X → ℝ, (∀ i, g i ∈ H) →
          R g ≤ (⨅ (a : Fin k → X → ℝ) (_ : ∀ i, a i ∈ H), R a) + ENNReal.ofReal δ →
          err g ≤ ENNReal.ofReal ε) ∧
    (∃ (P : Measure (Unit × Fin 2)) (_ : IsProbabilityMeasure P) (h g : Fin 2 → Unit → ℝ),
      (∀ᵐ p ∂P, ∀ j, j ≠ p.2 → h j p.1 < h p.2 p.1) ∧
      (∫⁻ p, ENNReal.ofReal (univ.sup' univ_nonempty (fun j => if j = p.2 then 0 else
          max 0 (g j p.1 - g p.2 p.1))) ∂P) = 0 ∧
      P {p | ∃ j, j ≠ p.2 ∧ g p.2 p.1 ≤ g j p.1} = 1) := by sorry

end FoundationsML.MultiClass
