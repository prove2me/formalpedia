-- Prove2me | solution 1 for HansonWright.exp_mul_quadraticForm_offDiagonal_le_average_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:05.903947+00:00
-- url     : https://prove2.me/submissions/3656a38b-df4b-426f-b7b7-bc045a077979

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_e6.hex_af.Thm_HansonWright_quadraticForm_offDiagonal_eq_average_cut
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (l : ℝ) :
    exp (l * quadraticForm (offDiagonalMatrix A) x) ≤
      (((Finset.univ : Finset (Fin n)).powerset).card : ℝ)⁻¹ *
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          exp (4 * l * quadraticForm (cutMatrix A s) x) := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
  let w : Finset (Fin n) → ℝ := fun _ => (P.card : ℝ)⁻¹
  let p : Finset (Fin n) → ℝ := fun s => 4 * l * quadraticForm (cutMatrix A s) x
  have hP_pos : 0 < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset _⟩
  have hw_nonneg : ∀ s ∈ P, 0 ≤ w s := by
    intro s hs
    dsimp [w]
    exact inv_nonneg.mpr hP_pos.le
  have hw_sum : ∑ s ∈ P, w s = 1 := by
    simp [w]
    field_simp [ne_of_gt hP_pos]
  have hp_mem : ∀ s ∈ P, p s ∈ (Set.univ : Set ℝ) := by
    simp
  have hconv := convexOn_exp.map_sum_le (s := Set.univ) (t := P)
    (w := w) (p := p) hw_nonneg hw_sum hp_mem
  have harg :
      (∑ s ∈ P, w s • p s) =
        l * quadraticForm (offDiagonalMatrix A) x := by
    rw [quadraticForm_offDiagonal_eq_average_cut A x]
    dsimp only [w, p]
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum]
    rw [← Finset.mul_sum]
    field_simp [ne_of_gt hP_pos]
    ring
  have hrhs :
      (∑ s ∈ P, w s • exp (p s)) =
        (P.card : ℝ)⁻¹ * ∑ s ∈ P,
          exp (4 * l * quadraticForm (cutMatrix A s) x) := by
    simp [w, p, smul_eq_mul, Finset.mul_sum]
  rw [harg, hrhs] at hconv
  simpa [P] using hconv
end HansonWright
