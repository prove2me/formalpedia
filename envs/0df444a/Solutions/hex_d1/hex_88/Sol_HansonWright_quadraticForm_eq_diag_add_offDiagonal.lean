-- Prove2me | solution 1 for HansonWright.quadraticForm_eq_diag_add_offDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:08.320594+00:00
-- url     : https://prove2.me/submissions/147633b7-61cf-48e9-b34b-c275e740dbf0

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
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm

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
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadraticForm A x =
      (∑ i, A i i * x i ^ 2) + quadraticForm (offDiagonalMatrix A) x := by
  classical
  unfold quadraticForm offDiagonalMatrix
  calc
    ∑ i, ∑ j, A i j * x i * x j
        = ∑ i, (A i i * x i ^ 2 +
            ∑ j, (if i = j then 0 else A i j) * x i * x j) := by
          apply Finset.sum_congr rfl
          intro i _
          have hdiag_sum :
              (∑ j, (if i = j then A i i * x i * x i else 0)) =
                A i i * x i * x i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji
              simp [hji.symm]
            · intro hi
              exact (hi (Finset.mem_univ i)).elim
          calc
            ∑ j, A i j * x i * x j
                = (∑ j, (if i = j then A i i * x i * x i else 0)) +
                    ∑ j, (if i = j then 0 else A i j) * x i * x j := by
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro j _
                  by_cases hij : i = j
                  · subst j
                    simp
                  · rw [if_neg hij, if_neg hij]
                    ring
            _ = A i i * x i ^ 2 +
                    ∑ j, (if i = j then 0 else A i j) * x i * x j := by
                  rw [hdiag_sum]
                  ring
    _ = (∑ i, A i i * x i ^ 2) +
          ∑ i, ∑ j, (if i = j then 0 else A i j) * x i * x j := by
          rw [Finset.sum_add_distrib]
end HansonWright
