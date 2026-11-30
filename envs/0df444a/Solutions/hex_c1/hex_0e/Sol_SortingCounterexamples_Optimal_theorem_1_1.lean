-- Prove2me | solution 1 for SortingCounterexamples.Optimal.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:45:21.454871+00:00
-- url     : https://prove2.me/submissions/7fdb99c7-e6c4-402c-9d3d-dd462cbbc0dd

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol
import Theorems.hex_06.hex_8a.Thm_SortingCounterexamples_Optimal_UB_upper_bound
import Theorems.hex_46.hex_08.Thm_SortingCounterexamples_Optimal_theorem_4_5

open MeasureTheory
open scoped ENNReal

open SortingCounterexamples.Optimal

theorem solution :
    (∃ C : ℝ, 0 < C ∧ ∃ A : (n : ℕ) → DetLearner n, ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
      ∀ (σ : Ranking n) (O : Oracle n), RunAdmissible (A n) O σ k →
        ((queries (A n) O : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (C * rate n k)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (L : Ω → DetLearner n), IsRandomizedLearner L →
        ∃ (σ : Ranking n) (O : Oracle n), Admissible O σ k ∧
          ENNReal.ofReal (c * rate n k) ≤ ∫⁻ ω, ((queries (L ω) O : ℕ∞) : ℝ≥0∞) ∂μ) :=
  ⟨UB.upper_bound, theorem_4_5⟩
