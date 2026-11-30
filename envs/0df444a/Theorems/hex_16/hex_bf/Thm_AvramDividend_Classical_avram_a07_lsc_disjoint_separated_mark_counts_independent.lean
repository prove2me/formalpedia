-- Prove2me | Theorems.hex_16.hex_bf.Thm_AvramDividend_Classical_avram_a07_lsc_disjoint_separated_mark_counts_independent
-- name    : AvramDividend.Classical.avram_a07_lsc_disjoint_separated_mark_counts_independent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:49:24.617286+00:00
-- url     : https://prove2.me/theorems/16bf330a-2ca5-5c91-8e09-3469c7abdc0d
-- title:
--   Mutual independence of intrinsic separated-mark jump counts in arbitrary activity
-- statement:
--   For every finite family of disjoint measurable negative mark sets separated from zero, the intrinsic jump counts at a fixed deterministic horizon are mutually independent, including for infinite total Lévy activity. Occupancy indicators within a cell are independent by union void laws; temporal row vectors are independent by past/future path independence. Regroup the independent array into independent mark-column sums. The proved collision estimate gives vanishing disagreement with the original counts, and independence passes to the limit.
-- source:
--   Original Avram finite mark band count laws, grid collision and independence.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_disjoint_separated_mark_counts_independent
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (m j : ℕ) (B : Fin m → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i))
    (hSep : ∀ i, B i ⊆ Iic (-(1 / ((j : ℝ) + 1))))
    (hDisj : Pairwise fun i k => Disjoint (B i) (B k)) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    iIndepFun (fun i ω => NX ω (Ioc 0 T ×ˢ B i)) P := by sorry
