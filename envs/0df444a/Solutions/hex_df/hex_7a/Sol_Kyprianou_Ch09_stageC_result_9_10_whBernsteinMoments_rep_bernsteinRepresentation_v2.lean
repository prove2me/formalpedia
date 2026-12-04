-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T13:29:15.266992+00:00
-- url     : https://prove2.me/submissions/8f3ff626-1ce6-4000-a917-2382c22fdbe7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_42.hex_7b.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone
import Theorems.hex_e5.hex_fe.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_cmHausdorffSequence
import Theorems.hex_45.hex_d6.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
import Theorems.hex_92.hex_c4.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_changeOfVariables
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ f : ℝ → ℝ,
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∃ σ : Measure ℝ, σ (Set.Iic 0) = 0 ∧
      ∀ x : ℝ, 0 < x → f x = ∫ t in Set.Ici (0 : ℝ), Real.exp (-x * t) ∂σ := by
  intro f hf
  have hB1 := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_cmHausdorffSequence
    f hf
  have hB1' : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (↑(k + i) + 1) := by
    intro j k
    have hcast : ∀ i : ℕ, ((k + i : ℕ) : ℝ) + 1 = (k : ℝ) + 1 + (i : ℝ) := by
      intro i
      push_cast
      ring
    have e : (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (↑(k + i) + 1))
        = ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f ((k : ℝ) + 1 + i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hcast i]
    rw [e]
    exact hB1 j k
  obtain ⟨γ, hγsupp, hγmom⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
      (fun k => f (k + 1)) hB1'
  exact Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_changeOfVariables
    f γ hf hγsupp hγmom
