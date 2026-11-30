-- Prove2me | solution 1 for HansonWright.quadraticForm_offDiagonal_eq_average_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:00:59.825158+00:00
-- url     : https://prove2.me/submissions/dd54d0b6-f991-4c8a-905b-629af145cb69

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_48.hex_c1.Thm_HansonWright_four_mul_sum_cut_quadraticForm_eq_card_mul_offDiagonal

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadraticForm (offDiagonalMatrix A) x =
      (4 / (((Finset.univ : Finset (Fin n)).powerset).card : ℝ)) *
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          quadraticForm (cutMatrix A s) x := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
  have hP_pos : 0 < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset _⟩
  have hmul := four_mul_sum_cut_quadraticForm_eq_card_mul_offDiagonal A x
  change quadraticForm (offDiagonalMatrix A) x =
    (4 / (P.card : ℝ)) * ∑ s ∈ P, quadraticForm (cutMatrix A s) x
  calc
    quadraticForm (offDiagonalMatrix A) x
        = (P.card : ℝ)⁻¹ * ((P.card : ℝ) *
            quadraticForm (offDiagonalMatrix A) x) := by
            field_simp [ne_of_gt hP_pos]
    _ = (P.card : ℝ)⁻¹ *
          (4 * ∑ s ∈ P, quadraticForm (cutMatrix A s) x) := by
            rw [← hmul]
    _ = (4 / (P.card : ℝ)) * ∑ s ∈ P, quadraticForm (cutMatrix A s) x := by
            field_simp [ne_of_gt hP_pos]
end HansonWright
