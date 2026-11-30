-- Prove2me | Theorems.hex_14.hex_0e.Thm_FoundationsML_ModelSelection_cv_finite_grid_expected_sqrt_oracle
-- name    : FoundationsML.ModelSelection.cv_finite_grid_expected_sqrt_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:23:29.757997+00:00
-- url     : https://prove2.me/theorems/140e1b4d-b17c-5ad4-b394-0ccd64c25e35
-- title:
--   Cross-validation over a finite grid: $\mathbb E[R(h_{\mathrm{CV}})]\le\bar R_k+\sqrt{2\bar R_k\log K/m_2}+2\log K/m_2$
-- statement:
--   A variance-sensitive bound on the expected error of cross-validation over a finite parameter grid.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. The sample is split into a training sample $S_1\sim D^{m_1}$ and an independent validation sample $S_2\sim D^{m_2}$, $m_2\ge1$. For each $S_1$ and grid point $k\in\{0,\dots,K-1\}$, let $h_{S_1,k}$ be a hypothesis trained on $S_1$, with measurable disagreement set, such that $S_1\mapsto R(h_{S_1,k})$ is measurable. Let $k_{\mathrm{cv}}(S_1,S_2)$ be a jointly measurable minimizer of the validation error over the grid, as in (4.7). Write $\bar R_k=\mathbb E_{S_1}[R(h_{S_1,k})]$. Then for every grid point $k$,
--   $$\mathbb E_{S_1,S_2}\big[R(h_{S_1,k_{\mathrm{cv}}})\big]\le\bar R_k+\sqrt{\frac{2\,\bar R_k\log K}{m_2}}+\frac{2\log K}{m_2}.$$
--
--   The expected excess of cross-validation over the best grid point, $\min_k\bar R_k$, is therefore at most $\sqrt{2\bar R_k\log K/m_2}+2\log K/m_2$. This is of order $\sqrt{\log K/m_2}$ in general and of order $\log K/m_2$ when the best grid point has small expected error.
--
--   **Formalization Note.** The expectation over $(S_1,S_2)$ is taken under $D^{m_1}\otimes D^{m_2}$. Joint measurability of $k_{\mathrm{cv}}$ and measurability of $S_1\mapsto R(h_{S_1,k})$ are assumed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, selection rule eq. (4.7) and the conditioning-on-S1 argument of Theorem 4.4), pp. 68-71; multiplicative exponential-moment bounds of Appendix D with an optimized multiplicative constant

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Expected square-root oracle inequality for cross-validation over a finite grid of `K` parameter
values (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Section 4.4, eq. (4.7), pp. 68-71): for every grid point `k`, with `R_k = E[R(h_{S₁,k})]`,
`E[R(h_{S₁,kcv})] ≤ R_k + √(2 R_k log K / m₂) + 2 log K / m₂`. -/
theorem cv_finite_grid_expected_sqrt_oracle {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (K : ℕ) (g : (Fin m1 → X) → Fin K → X → Y)
    (hA : ∀ S1 j, MeasurableSet {x | g S1 j x ≠ c x})
    (hR_meas : ∀ j, Measurable (fun S1 => GeneralizationError D c (g S1 j)))
    (kcv : (Fin m1 → X) → (Fin m2 → X) → Fin K)
    (hkcv_meas : Measurable (fun p : (Fin m1 → X) × (Fin m2 → X) => kcv p.1 p.2))
    (hsel : ∀ S1 S2 j, EmpiricalError S2 c (g S1 (kcv S1 S2)) ≤ EmpiricalError S2 c (g S1 j))
    (k : Fin K) :
    ∫ p, GeneralizationError D c (g p.1 (kcv p.1 p.2))
        ∂(Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))) ≤
      ∫ S1, GeneralizationError D c (g S1 k) ∂(Measure.pi (fun _ : Fin m1 => D)) +
        Real.sqrt (2 * (∫ S1, GeneralizationError D c (g S1 k) ∂(Measure.pi (fun _ : Fin m1 => D))) *
          Real.log K / m2) + 2 * Real.log K / m2 := by sorry

end FoundationsML.ModelSelection
