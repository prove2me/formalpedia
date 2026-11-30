-- Prove2me | Theorems.hex_11.hex_28.Thm_FoundationsML_ModelSelection_cv_finite_grid_expected_one_plus_eps
-- name    : FoundationsML.ModelSelection.cv_finite_grid_expected_one_plus_eps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:18.739124+00:00
-- url     : https://prove2.me/theorems/11283ca8-d7ee-55cf-a1ad-5971e2520d7f
-- title:
--   Cross-validation over a finite grid in expectation: $\mathbb E[R(h_{\mathrm{CV}})]\le(1+\varepsilon)\mathbb E[R(h_{S_1,k})]+\frac{(1+\varepsilon)^2\log K}{2\varepsilon m_2}$
-- statement:
--   An in-expectation guarantee for cross-validation over a finite parameter grid, the most common way the method of Section 4.4 is used in practice. On average, the selected parameter is nearly as good as the best fixed grid point.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. The sample is split into a training sample $S_1\sim D^{m_1}$ and an independent validation sample $S_2\sim D^{m_2}$, $m_2\ge1$. For each $S_1$ and each grid point $k\in\{0,\dots,K-1\}$, let $h_{S_1,k}$ be a hypothesis trained on $S_1$, with measurable disagreement set, such that $S_1\mapsto R(h_{S_1,k})$ is measurable. Let $k_{\mathrm{cv}}(S_1,S_2)$ be a jointly measurable minimizer of the validation error $\widehat R_{S_2}(h_{S_1,k})$ over the grid, as in (4.7). Then for every grid point $k$ and every $\varepsilon>0$,
--   $$\mathbb E_{S_1,S_2}\big[R(h_{S_1,k_{\mathrm{cv}}})\big]\le(1+\varepsilon)\,\mathbb E_{S_1}\big[R(h_{S_1,k})\big]+\frac{(1+\varepsilon)^2}{2\varepsilon}\cdot\frac{\log K}{m_2}.$$
--
--   The price of selecting among $K$ grid points is only logarithmic in $K$ and of order $1/m_2$, at the cost of the factor $1+\varepsilon$. Optimizing $\varepsilon$ gives an additive excess of order $\sqrt{\mathbb E[R(h_{S_1,k})]\log K/m_2}+\log K/m_2$.
--
--   **Formalization Note.** The expectation over $(S_1,S_2)$ is taken under $D^{m_1}\otimes D^{m_2}$. Joint measurability of $k_{\mathrm{cv}}$ and measurability of $S_1\mapsto R(h_{S_1,k})$ are assumed so that both sides are genuine expectations.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, selection rule eq. (4.7) and the conditioning-on-S1 argument of Theorem 4.4), pp. 68-71; multiplicative exponential-moment bounds of Appendix D, Jensen's inequality, and Fubini

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Expected oracle inequality for cross-validation over a finite grid of `K` parameter values
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4,
eq. (4.7), pp. 68-71): if `kcv` minimizes the validation error over the grid, then for every grid
point `k` and `ε > 0`, `E[R(h_{S₁,kcv})] ≤ (1+ε) E[R(h_{S₁,k})] + (1+ε)² log K/(2ε m₂)`. -/
theorem cv_finite_grid_expected_one_plus_eps {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (K : ℕ) (g : (Fin m1 → X) → Fin K → X → Y)
    (hA : ∀ S1 j, MeasurableSet {x | g S1 j x ≠ c x})
    (hR_meas : ∀ j, Measurable (fun S1 => GeneralizationError D c (g S1 j)))
    (kcv : (Fin m1 → X) → (Fin m2 → X) → Fin K)
    (hkcv_meas : Measurable (fun p : (Fin m1 → X) × (Fin m2 → X) => kcv p.1 p.2))
    (hsel : ∀ S1 S2 j, EmpiricalError S2 c (g S1 (kcv S1 S2)) ≤ EmpiricalError S2 c (g S1 j))
    (ε : ℝ) (hε : 0 < ε) (k : Fin K) :
    ∫ p, GeneralizationError D c (g p.1 (kcv p.1 p.2))
        ∂(Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))) ≤
      (1 + ε) * ∫ S1, GeneralizationError D c (g S1 k) ∂(Measure.pi (fun _ : Fin m1 => D)) +
        (1 + ε) ^ 2 * Real.log K / (2 * ε * m2) := by sorry

end FoundationsML.ModelSelection
