-- Prove2me | Theorems.hex_0a.hex_a9.Thm_NearlyOptimalListLabeling_lemma21
-- name    : NearlyOptimalListLabeling.lemma21
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T21:58:00.254152+00:00
-- url     : https://prove2.me/theorems/0aa95c2c-3e88-5a7e-9545-a6f05b8eb1bd
-- title:
--   Lemma 21 — lower tail from a variance–drift bound
-- statement:
--   Let $Z_1,\ldots,Z_s$ be measurable increments and let $\mu_j,V_j$ be their conditional means and variances given preceding increments. Suppose $A,B,C>0$, $4A\le B\le1$, and almost surely $|Z_j|\le A$ and $V_j\le B\mu_j+C$ for every $j$. For $q\ge\max(2sC/B,16B)$,
--   $$
--   \Pr\!\left(\sum_j Z_j<-q\right)\le 3e^{-q/(16B)}.
--   $$
--
--   The bound applies on an arbitrary probability space and uses the variance given the natural history.
--
--   **Formalization note.** The real increments are measurable on a probability space, with the natural filtration of preceding increments and almost-sure inequalities. These hypotheses are explicit so conditional means and variances have the meaning used in §7.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §7, pp. 23–25. https://arxiv.org/pdf/2405.00807v1#page=24

import Definitions.hex_d1.hex_2c.Def_NearlyOptimalListLabeling_Concentration
open MeasureTheory

namespace NearlyOptimalListLabeling

theorem lemma21 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : ℕ} (Z : Fin s → Ω → ℝ)
    {A B C q : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hAB : 4 * A ≤ B) (hB₁ : B ≤ 1)
    (hb : BoundedIncrements μ Z A) (hdrift : VarianceDrift μ Z B C)
    (hq : max (2 * s * C / B) (16 * B) ≤ q) :
    μ.real {ω | processSum Z ω < -q} ≤ 3 * Real.exp (-q / (16 * B)) := by sorry

end NearlyOptimalListLabeling
