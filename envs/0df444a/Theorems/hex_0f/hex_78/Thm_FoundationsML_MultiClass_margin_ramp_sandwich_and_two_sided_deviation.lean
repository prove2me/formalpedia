-- Prove2me | Theorems.hex_0f.hex_78.Thm_FoundationsML_MultiClass_margin_ramp_sandwich_and_two_sided_deviation
-- name    : FoundationsML.MultiClass.margin_ramp_sandwich_and_two_sided_deviation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:15:26.178203+00:00
-- url     : https://prove2.me/theorems/0f781beb-71f3-4125-a2c2-904034da75fc
-- title:
--   Ramp sandwiches $P_n\{f\le0\}\le P_n\varphi_1(f/\delta)\le P_n\{f\le\delta\}$ and the two-sided bound $|P_n\{f\le0\}-P\{f\le0\}|\le P_n\{|f|\le\delta\}+E$
-- statement:
--   This is the deterministic step by which Koltchinskii and Panchenko derive their two-sided margin bound (Theorem 4) from the one-sided Theorems 2 and 3.
--
--   Let $P$ and $P_n$ be probability measures on a measurable space $S$, let $f:S\to\mathbb R$ be measurable, and let $\delta>0$ and $E\in\mathbb R$. Consider the two ramp functions
--   $$
--   \varphi_1(u)=\max\{0,\min\{1,1-u\}\},\qquad \varphi_2(u)=\max\{0,\min\{1,-u\}\}.
--   $$
--   So $\varphi_1$ equals $1$ on $(-\infty,0]$ and $0$ on $[1,\infty)$, and $\varphi_2$ equals $1$ on $(-\infty,-1]$ and $0$ on $[0,\infty)$; both are linear in between. Then:
--
--   1. (upper ramp)
--   $$
--   P_n\{f\le0\}\;\le\;P_n\varphi_1(f/\delta)\;\le\;P_n\{f\le0\}+P_n\{0<f\le\delta\};
--   $$
--   2. (lower ramp)
--   $$
--   P_n\{f\le0\}-P_n\{-\delta<f\le0\}\;\le\;P_n\varphi_2(f/\delta)\;\le\;P_n\{f\le0\};
--   $$
--   3. (combination) if $P\{f\le0\}\le P_n\varphi_1(f/\delta)+E$ and $P\{f\le0\}\ge P_n\varphi_2(f/\delta)-E$, then
--   $$
--   \big|P_n\{f\le0\}-P\{f\le0\}\big|\;\le\;P_n\{|f|\le\delta\}+E .
--   $$
--
--   In the paper, $E=\Delta_n(\mathcal F;\delta)+t/\sqrt n$. The hypotheses of item 3 are the conclusions of Theorem 2 with $\varphi_1\ge I_{(-\infty,0]}$ and of Theorem 3 with $\varphi_2\le I_{(-\infty,0]}$. Item 3 is the first bound of Theorem 4 at a fixed $\delta$.
--
--   **Formalization Note** Here $P_n$ is an arbitrary probability measure; the empirical measure of a sample is a special case. Writing $\mu$ for $P$ or $P_n$, $\mu\{\cdot\}$ is `μ.real` and $P_n\varphi(f/\delta)$ is the Bochner integral.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, pp. 8-9: 'The bounds of theorems 2 and 3 easily imply ... P{f<=0} > P_n{f<=0} + inf_delta [P_n{0<f<=delta} + Delta_n(F;delta)] + t/sqrt n ... and ... P{f<=0} < P_n{f<=0} - inf_delta [P_n{-delta<f<=0} + Delta_n] - t/sqrt n ... To prove this it is enough to take phi equal to 1 for x<=0, 0 for x>=1 and linear in between in the case of the first bound; in the case of the second bound, the choice of phi is 1 for x<=-1, 0 for x>=0 and linear in between', and the combination giving Theorem 4 (first bound)

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

namespace FoundationsML.MultiClass

open MeasureTheory
theorem margin_ramp_sandwich_and_two_sided_deviation {S : Type} [MeasurableSpace S] (P Pn : Measure S) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Pn] (f : S → ℝ) (hf : Measurable f) (δ E : ℝ) (hδ : 0 < δ) :
    let φ₁ : ℝ → ℝ := fun u => max 0 (min 1 (1 - u))
    let φ₂ : ℝ → ℝ := fun u => max 0 (min 1 (-u))
    (Pn.real {x | f x ≤ 0} ≤ ∫ x, φ₁ (f x / δ) ∂Pn ∧
      ∫ x, φ₁ (f x / δ) ∂Pn ≤ Pn.real {x | f x ≤ 0} + Pn.real {x | 0 < f x ∧ f x ≤ δ}) ∧
    (∫ x, φ₂ (f x / δ) ∂Pn ≤ Pn.real {x | f x ≤ 0} ∧
      Pn.real {x | f x ≤ 0} - Pn.real {x | -δ < f x ∧ f x ≤ 0} ≤ ∫ x, φ₂ (f x / δ) ∂Pn) ∧
    (P.real {x | f x ≤ 0} ≤ ∫ x, φ₁ (f x / δ) ∂Pn + E →
      ∫ x, φ₂ (f x / δ) ∂Pn - E ≤ P.real {x | f x ≤ 0} →
      |Pn.real {x | f x ≤ 0} - P.real {x | f x ≤ 0}| ≤ Pn.real {x | |f x| ≤ δ} + E) := by sorry

end FoundationsML.MultiClass
