-- Prove2me | Theorems.hex_1c.hex_b8.Thm_FoundationsML_ModelSelection_srm_learning_guarantee_pointwise_separable
-- name    : FoundationsML.ModelSelection.srm_learning_guarantee_pointwise_separable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:10:20.570837+00:00
-- url     : https://prove2.me/theorems/1cb8de56-2e4c-4d9f-bdfb-35fd3bb45f08
-- title:
--   SRM learning guarantee (Theorem 4.2) for pointwise-separable hypothesis sets
-- statement:
--   Structural risk minimization learning guarantee (Theorem 4.2) for nested families of **pointwise-separable** hypothesis sets.
--
--   Let $D$ be a probability distribution on a measurable space $X$, $c : X\to\{-1,+1\}$ a measurable target concept, and $(H_k)_{k\ge1}$ a nested family ($H_k\subseteq H_{k+1}$) of sets of measurable hypotheses $h : X\to\{-1,+1\}$, with $H=\bigcup_{k\ge1}H_k\neq\emptyset$. Assume in addition that every $H_k$ is pointwise separable: there is a countable $H_k^0\subseteq H_k$ such that every $h\in H_k$ is the pointwise limit of a sequence in $H_k^0$. For $h\in H$ let $k(h)$ be the least index with $h\in H_{k(h)}$. Let $m\ge1$, and let $h_S^{SRM}$ be any selection rule that, for every sample $S$ of size $m$, returns a hypothesis of $H$ minimizing
--   $$F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\frac{\log k}{m}}$$
--   over all $k\ge1$ and $h\in H_k$ (its own value being $F_{k(h_S^{SRM})}(h_S^{SRM})$). Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$,
--   $$R(h_S^{SRM})\le\inf_{h\in H}\Big(R(h)+2\,\mathfrak R_m(H_{k(h)})+\sqrt{\frac{\log k(h)}{m}}\Big)+\sqrt{\frac{2\log(3/\delta)}{m}}.$$
--   Here $R(h)=\Pr_{x\sim D}[h(x)\neq c(x)]$, $\widehat R_S(h)$ is the empirical error on $S$, and $\mathfrak R_m(H_k)$ is the Rademacher complexity of $H_k$.
--
--   This is the book's Theorem 4.2 with the measurability of the uniform deviations $\sup_{h\in H_k}\big(R(h)-\widehat R_S(h)\big)$ — implicit in the book and not implied by the hypotheses of the platform statement `srm_learning_guarantee_v2`, which only assume measurability of the empirical Rademacher complexity — supplied by the standard pointwise-separability condition. It covers, e.g., every countable $H_k$ and parametric families such as threshold, interval or linear classifiers with rational-parameter dense subfamilies.
--
--   **Formalization Note.** All hypotheses and the conclusion are copied verbatim from `srm_learning_guarantee_v2`; the only addition is `hsep`. The probability of a possibly non-measurable event is Lean's outer measure, as in the original statement.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, Theorem 4.2, p. 66 (proof pp. 66-67, Eq. (4.5))

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.2 (SRM learning guarantee; Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., MIT Press 2018, p. 66) under the additional standard measurability
hypothesis `hsep`: each `H_k` is pointwise separable (a countable `H0 ⊆ H_k` whose pointwise
sequential closure contains `H_k`). Otherwise identical to `srm_learning_guarantee_v2`. -/
theorem srm_learning_guarantee_pointwise_separable {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hsep : ∀ k, 1 ≤ k → ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ Hk k ∧
      ∀ h ∈ Hk k, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (hSRM : (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ S, ∃ k, 1 ≤ k ∧ hSRM S ∈ Hk k)
    (hSRM_min : ∀ S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (hHne : (⋃ k ≥ 1, Hk k).Nonempty)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | GeneralizationError D c (hSRM S) ≤
        sInf ((fun h => GeneralizationError D c h +
            2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
            Real.sqrt (Real.log (LeastIndex Hk h) / m)) '' (⋃ k ≥ 1, Hk k)) +
        Real.sqrt (2 * Real.log (3 / δ) / m)}).toReal := by sorry

end FoundationsML.ModelSelection
