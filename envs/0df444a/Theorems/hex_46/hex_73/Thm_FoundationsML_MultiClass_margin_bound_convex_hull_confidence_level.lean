-- Prove2me | Theorems.hex_46.hex_73.Thm_FoundationsML_MultiClass_margin_bound_convex_hull_confidence_level
-- name    : FoundationsML.MultiClass.margin_bound_convex_hull_confidence_level
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:48.740361+00:00
-- url     : https://prove2.me/theorems/467318e2-67d4-5408-b849-f7e2b3fd5e3a
-- title:
--   Voting classifiers: w.p. $\ge1-\alpha$, $P\{\tilde f\le0\}\le\inf_\delta[P_n\{\tilde f\le\delta\}+\frac8\delta R_n(\mathcal H)+\cdots]+t_\alpha/\sqrt n$ on $\mathrm{conv}(\mathcal H)$
-- statement:
--   This is the confidence-level form of the margin bound for voting classifiers on p. 26 of Koltchinskii and Panchenko. Theorem 12 is specialised to empirical margin frequencies $P_n\{\tilde f\le\delta\}$ and to a prescribed failure probability $\alpha$.
--
--   Let $\mathcal H=\{h_j:j\in\iota\}$ be a countable, uniformly bounded family of measurable functions $S\to\mathbb R$, and let $\mathrm{conv}(\mathcal H)$ be its closed convex hull: the pointwise limits of convex combinations of members of $\mathcal H$. Labelled examples $Z_i=(X_i,Y_i)\in S\times\{-1,1\}$ are i.i.d. with law $P$, $P_n$ is their empirical measure, and $\tilde f(x,y)=yf(x)$. Let
--   $$
--   R_n(\mathcal H)=\mathbb E\sup_{h\in\mathcal H}\Big|\frac1n\sum_{i=1}^n\varepsilon_ih(X_i)\Big|
--   $$
--   be the Rademacher average of the base class. Then for every $\alpha\in(0,1)$ and $n\ge1$, with probability at least $1-\alpha$, every $f\in\mathrm{conv}(\mathcal H)$ satisfies
--   $$
--   P\{\tilde f\le0\}\le\inf_{\delta\in(0,1]}\Big[P_n\{\tilde f\le\delta\}+\frac8\delta R_n(\mathcal H)+\Big(\frac{\log\log_2(2\delta^{-1})}{n}\Big)^{1/2}\Big]+\frac{t_\alpha}{\sqrt n},\qquad t_\alpha=\sqrt{\tfrac12\log\tfrac2\alpha}.
--   $$
--
--   Since a classifier $f_S$ produced by boosting, bagging or another voting method from the training sample is a convex combination of base classifiers, the bound applies to it. When $\mathcal H$ is a VC class, $R_n(\mathcal H)\le C\sqrt{V(\mathcal H)/n}$, so this improves the bound of Schapire, Freund, Bartlett and Lee (1998) by removing a factor $\log(n/V(\mathcal H))$.
--
--   **Formalization Note** The statement bounds the outer probability of the exceptional event by $\alpha$. Labels are encoded as `Bool`, with $y=1$ for `true`. $P_n\{\tilde f\le\delta\}$ is the fraction of indices $i$ with $Y_if(X_i)\le\delta$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 5, consequence of Theorem 12 for voting classifiers with t_alpha = sqrt((1/2) log(2/alpha)), p. 26 (arXiv version)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Filter Topology

theorem margin_bound_convex_hull_confidence_level {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hHb : ∃ B : ℝ, ∀ j x, |H j x| ≤ B)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let Rn : ℝ := ∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => P)
    let C : Set (S → ℝ) := {f | ∃ fN : ℕ → S → ℝ,
        (∀ x, Tendsto (fun N => fN N x) atTop (𝓝 (f x))) ∧
        ∀ N, ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
          (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, h j ∈ Set.range H) ∧ fN N = ∑ j, w j • h j}
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool | ∃ f ∈ C,
        (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ((univ.filter fun i : Fin n =>
            (if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 ≤ δ).card : ℝ) + 8 / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) +
        Real.sqrt (1 / 2 * Real.log (2 / α)) / Real.sqrt n} ≤
      ENNReal.ofReal α := by sorry

end FoundationsML.MultiClass
