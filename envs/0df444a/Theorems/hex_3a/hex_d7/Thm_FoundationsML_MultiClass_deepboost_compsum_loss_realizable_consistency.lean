-- Prove2me | Theorems.hex_3a.hex_d7.Thm_FoundationsML_MultiClass_deepboost_compsum_loss_realizable_consistency
-- name    : FoundationsML.MultiClass.deepboost_compsum_loss_realizable_consistency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:33:28.408405+00:00
-- url     : https://prove2.me/theorems/3ad76806-316c-5121-8edd-f44dbac8ceeb
-- title:
--   Realizable $H$-consistency of the $F_{\mathrm{compsum}}$ DeepBoost loss (e.g. $\Phi_1=\log(1+u)$, $\Phi_2=e^{u+1}$)
-- statement:
--   Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014, Section 3.2) introduce the objective $F_{\mathrm{compsum}}$, Eq. (9). Its loss composes an outer function $\Phi_1$ with a sum over the wrong labels of an inner function $\Phi_2$. They state that, in the common case $\Phi_1(u)=\log(1+u)$ and $\Phi_2(u)=\exp(u+1)$, this loss is $H$-consistent. The proof is in Appendix C, which is not available. This theorem proves the *realizable* form of the claim (Long and Servedio, 2013), the same notion the paper uses for $F_{\mathrm{sum}}$ and $F_{\max}$. It holds for a class of pairs $(\Phi_1,\Phi_2)$ that contains the paper's choice.
--
--   **Setting.**
--
--   - $\mathcal Y$ is a finite label set, and $D$ is a probability distribution on $\mathcal X\times\mathcal Y$.
--   - $h_1,\dots,h_N:\mathcal X\times\mathcal Y\to[0,1]$ are measurable base scorers, and $f_\alpha=\sum_j\alpha_jh_j$ for $\alpha\in\mathbb R^N$.
--   - $\Phi_1:\mathbb R\to\mathbb R$ is non-decreasing, continuous at $0$, and satisfies $\Phi_1(0)=0$.
--   - $\Phi_2:\mathbb R\to\mathbb R$ is non-decreasing and nonnegative, and satisfies $\Phi_2(u)\to0$ as $u\to-\infty$.
--   - $\Phi_1(\Phi_2(1))>0$.
--
--   For $\Phi_1(u)=\log(1+u)$ and $\Phi_2(u)=e^{u+1}$, the constant is $\Phi_1(\Phi_2(1))=\log(1+e^2)$. (Only the values of $\Phi_1$ on $[0,\infty)$ matter, so any non-decreasing extension of $\log(1+u)$ to negative $u$ can be used.)
--
--   The surrogate risk of the $F_{\mathrm{compsum}}$ loss is
--   $$
--   \mathcal R_{\mathrm{comp}}(\alpha)=\mathbb E_{(x,y')\sim D}\Big[\Phi_1\Big(\sum_{y\ne y'}\Phi_2\big(1-(f_\alpha(x,y')-f_\alpha(x,y))\big)\Big)\Big].
--   $$
--   The multi-class error, counting ties as errors, is
--   $$
--   \mathrm{err}(\alpha)=\Pr_{(x,y')\sim D}\big[\exists\,y\ne y':\ f_\alpha(x,y')\le f_\alpha(x,y)\big].
--   $$
--
--   **Statement.**
--
--   1. For every $\alpha$, $\mathcal R_{\mathrm{comp}}(\alpha)\ge0$ and $\mathrm{err}(\alpha)\le\mathcal R_{\mathrm{comp}}(\alpha)/\Phi_1(\Phi_2(1))$.
--   2. Suppose some $\alpha_0\ge0$ has $\mathrm{err}(\alpha_0)=0$. Then the following hold.
--      - $\inf_{\alpha\ge0}\mathcal R_{\mathrm{comp}}(\alpha)=0$.
--      - Every sequence with $\mathcal R_{\mathrm{comp}}(\alpha_n)\to0$ satisfies $\mathrm{err}(\alpha_n)\to0$.
--
--   This is realizable $H$-consistency of the $F_{\mathrm{compsum}}$ loss. The general (non-realizable) $H$-consistency claimed in the paper is a calibration statement and is not covered here.
--
--   **Formalization Note.** The inner sum over $y\ne y'$ is written as a sum over all labels, with the term $y=y'$ set to $0$. $\mathcal Y$ carries the discrete $\sigma$-algebra.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 3.2, Eq. (9) (F_compsum) and the claim 'in the common case where Phi1(u) = log(1 + u) and Phi2(u) = exp(u + 1), the loss function associated to Fcompsum is H-consistent' (Appendix C, not available). Proved here in the realizable sense of Long and Servedio (2013) for every non-decreasing Phi1 continuous at 0 with Phi1(0)=0 and every non-decreasing nonnegative Phi2 tending to 0 at -infinity, with Phi1(Phi2(1)) > 0; base scorers valued in [0,1]

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Filter Topology

open Finset in
theorem deepboost_compsum_loss_realizable_consistency {X L : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L]
    [MeasurableSpace L] [DiscreteMeasurableSpace L] {N : ℕ}
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (h : Fin N → X × L → ℝ) (hmeas : ∀ j, Measurable (h j)) (h01 : ∀ j z, 0 ≤ h j z ∧ h j z ≤ 1)
    (Φ₁ Φ₂ : ℝ → ℝ) (hΦ₁m : Monotone Φ₁) (hΦ₁0 : Φ₁ 0 = 0) (hΦ₁c : ContinuousAt Φ₁ 0)
    (hΦ₂m : Monotone Φ₂) (hΦ₂0 : ∀ u, 0 ≤ Φ₂ u) (hΦ₂lim : Tendsto Φ₂ atBot (𝓝 0))
    (hpos : 0 < Φ₁ (Φ₂ 1)) :
    let f : (Fin N → ℝ) → X × L → ℝ := fun α z => ∑ j, α j * h j z
    let T : (Fin N → ℝ) → X × L → L → ℝ := fun α p y =>
      if y = p.2 then 0 else Φ₂ (1 - (f α p - f α (p.1, y)))
    let ℛcomp : (Fin N → ℝ) → ℝ := fun α => ∫ p, Φ₁ (∑ y : L, T α p y) ∂D
    let err : (Fin N → ℝ) → ℝ := fun α => (D {p | ∃ y, y ≠ p.2 ∧ f α p ≤ f α (p.1, y)}).toReal
    (∀ α, 0 ≤ ℛcomp α ∧ err α ≤ ℛcomp α / Φ₁ (Φ₂ 1)) ∧
    ((∃ α₀ : Fin N → ℝ, (∀ j, 0 ≤ α₀ j) ∧ err α₀ = 0) →
      (∀ ε > 0, ∃ α : Fin N → ℝ, (∀ j, 0 ≤ α j) ∧ ℛcomp α < ε) ∧
        ∀ αs : ℕ → Fin N → ℝ, Tendsto (fun n => ℛcomp (αs n)) atTop (𝓝 0) →
          Tendsto (fun n => err (αs n)) atTop (𝓝 0)) := by sorry

end FoundationsML.MultiClass
