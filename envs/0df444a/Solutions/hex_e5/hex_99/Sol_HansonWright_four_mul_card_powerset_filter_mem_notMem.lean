-- Prove2me | solution 1 for HansonWright.four_mul_card_powerset_filter_mem_notMem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:59:13.123507+00:00
-- url     : https://prove2.me/submissions/97f4560c-8d3f-44a3-977f-48e2cda871f4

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
import Theorems.hex_f9.hex_57.Thm_HansonWright_card_powerset_filter_mem_notMem_eq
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
theorem _root_.solution {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    4 * (((Finset.univ : Finset (Fin n)).powerset.filter
      (fun s => i ∈ s ∧ j ∉ s)).card) =
      ((Finset.univ : Finset (Fin n)).powerset).card := by
  classical
  let T : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase i).erase j
  have hcard_filter :
      (((Finset.univ : Finset (Fin n)).powerset.filter
        (fun s => i ∈ s ∧ j ∉ s)).card) = T.powerset.card := by
    simpa [T] using card_powerset_filter_mem_notMem_eq (n := n) hij
  have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i := by
    rw [Finset.mem_erase]
    exact ⟨hij.symm, Finset.mem_univ j⟩
  have hT_card_add :
      T.card + 2 = (Finset.univ : Finset (Fin n)).card := by
    have h1 :
        ((Finset.univ : Finset (Fin n)).erase i).card + 1 =
          (Finset.univ : Finset (Fin n)).card :=
      Finset.card_erase_add_one (Finset.mem_univ i)
    have h2 :
        T.card + 1 = ((Finset.univ : Finset (Fin n)).erase i).card := by
      dsimp [T]
      exact Finset.card_erase_add_one hj_mem
    omega
  rw [hcard_filter, Finset.card_powerset, Finset.card_powerset]
  rw [← hT_card_add]
  rw [Nat.pow_add]
  norm_num
  rw [Nat.mul_comm]
end HansonWright
