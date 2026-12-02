-- Prove2me | solution 1 for weighted_reverse_young_finset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:07.732727+00:00
-- url     : https://prove2.me/submissions/e8b94bf8-ef5e-424c-8af9-5807cb48e1b2

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Theorems.hex_9b.hex_c5.Thm_reverse_young_of_nonneg

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing
theorem _root_.solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r s : ℝ) (hr : r < 0) (hs0 : 0 < s) (hs1 : s < 1) (hrs : 1 / r + 1 / s = 1)
    (x : ι → ℝ) (y : κ → ℝ) (c : ι → κ → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 ≤ y j) (hc : ∀ i j, 0 ≤ c i j)
    (hrow : ∀ i, (∑ j, c i j) = 1) (hcol : ∀ j, (∑ i, c i j) = 1) :
    (∑ i, x i ^ r) / r + (∑ j, y j ^ s) / s
      ≤ ∑ i, ∑ j, x i * y j * c i j := by
  calc
    (∑ i, x i ^ r) / r + (∑ j, y j ^ s) / s
        = (∑ i, x i ^ r / r) + (∑ j, y j ^ s / s) := by
      simp [Finset.sum_div]
    _ = (∑ i, x i ^ r / r * (∑ j, c i j)) +
        (∑ j, y j ^ s / s * (∑ i, c i j)) := by
      simp [hrow, hcol]
    _ = (∑ i, ∑ j, x i ^ r / r * c i j) +
        (∑ i, ∑ j, y j ^ s / s * c i j) := by
      congr 1
      · simp_rw [Finset.mul_sum]
      · simp_rw [Finset.mul_sum, Finset.sum_comm (f := fun j i => y j ^ s / s * c i j)]
    _ = ∑ i, ∑ j, (x i ^ r / r + y j ^ s / s) * c i j := by
      simp_rw [← Finset.sum_add_distrib, ← add_mul]
    _ ≤ ∑ i, ∑ j, x i * y j * c i j := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_right
        (reverse_young_of_nonneg (hx i) (hy j) hr hs0 hs1 hrs) (hc i j)
