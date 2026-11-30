-- Prove2me | solution 1 for LevyStochCalc.Ito.JumpFormulaCutoff.exists_globalBound_cutoffFun_u2082__c12_p2m_e4ab12abdaa0
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:32:05.781619+00:00
-- url     : https://prove2.me/submissions/fd1559a8-3060-4dc0-81c4-6639cd29a9c8

import Definitions.hex_f7.hex_67.Def_LevyStochCalc_Ito_CutoffGlobalBounds_F000
import Definitions.hex_54.hex_54.Def_LevyStochCalc_Ito_CutoffJumpTransfer_F000
import Definitions.hex_31.hex_56.Def_LevyStochCalc_Ito_JumpFormulaContinuityC12_F000
import Theorems.hex_3b.hex_38.Thm_LevyStochCalc_Ito_JumpFormula_exists_bound_on_box_c12
open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal
namespace LevyStochCalc.Ito.JumpFormulaCutoff
open LevyStochCalc.Ito.JumpFormula
variable {n : ℕ} {u : ℝ → (Fin n → ℝ) → ℝ}
theorem _root_.solution (hu : IsC12 u) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ s x, |timeDeriv (cutoffFun₂ u R) s x| ≤ K) ∧
      (∀ s x i, |gradient (cutoffFun₂ u R) s x i| ≤ K) ∧
      (∀ s x i j, |hessian (cutoffFun₂ u R) s x i j| ≤ K) := by
  obtain ⟨K, hK0, hKt, hKg, hKh⟩ :=
    exists_bound_on_box_c12 (isC12_cutoffFun₂ hu R) (-(2 * R)) (2 * R) (2 * R)
  refine ⟨K, hK0, fun s x => ?_, fun s x i => ?_, fun s x i j => ?_⟩
  · by_cases hz : 2 * R < ‖((s, x) : ℝ × (Fin n → ℝ))‖
    · rw [timeDeriv_cutoffFun₂_eq_zero hR hz, abs_zero]
      exact hK0
    · have hz' : ‖((s, x) : ℝ × (Fin n → ℝ))‖ ≤ 2 * R := not_lt.mp hz
      simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hz'
      exact hKt s x (abs_le.mp hz'.1) hz'.2
  · by_cases hz : 2 * R < ‖((s, x) : ℝ × (Fin n → ℝ))‖
    · rw [gradient_cutoffFun₂_eq_zero hR hz i, abs_zero]
      exact hK0
    · have hz' : ‖((s, x) : ℝ × (Fin n → ℝ))‖ ≤ 2 * R := not_lt.mp hz
      simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hz'
      exact hKg s x (abs_le.mp hz'.1) hz'.2 i
  · by_cases hz : 2 * R < ‖((s, x) : ℝ × (Fin n → ℝ))‖
    · rw [hessian_cutoffFun₂_eq_zero hR hz i j, abs_zero]
      exact hK0
    · have hz' : ‖((s, x) : ℝ × (Fin n → ℝ))‖ ≤ 2 * R := not_lt.mp hz
      simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hz'
      exact hKh s x (abs_le.mp hz'.1) hz'.2 i j
end LevyStochCalc.Ito.JumpFormulaCutoff
namespace LevyStochCalc.Ito.CutoffPath
open LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
open LevyStochCalc.Ito.JumpFormula LevyStochCalc.Ito.JumpFormulaCutoff
open LevyStochCalc.Ito.JumpSplitting LevyStochCalc.Ito.JumpSide
open LevyStochCalc.Probability
universe u v
section Transfer
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {n d : ℕ}
end Transfer
end LevyStochCalc.Ito.CutoffPath
