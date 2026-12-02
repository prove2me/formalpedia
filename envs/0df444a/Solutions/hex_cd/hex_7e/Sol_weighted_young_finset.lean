-- Prove2me | solution 1 for weighted_young_finset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:48:56.540304+00:00
-- url     : https://prove2.me/submissions/f6e11d2f-0ef2-4db5-aa37-376ebddd3e84

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing
theorem _root_.solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p q : ℝ) (hpq : p.HolderConjugate q)
    (x : ι → ℝ) (y : κ → ℝ) (c : ι → κ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hc : ∀ i j, 0 ≤ c i j)
    (hrow : ∀ i, (∑ j, c i j) = 1) (hcol : ∀ j, (∑ i, c i j) = 1) :
    (∑ i, ∑ j, x i * y j * c i j)
      ≤ (∑ i, x i ^ p) / p + (∑ j, y j ^ q) / q := by
  calc
    (∑ i, ∑ j, x i * y j * c i j)
        ≤ ∑ i, ∑ j, ((x i ^ p) / p + (y j ^ q) / q) * c i j := by
      refine Finset.sum_le_sum ?_
      intro i hi
      refine Finset.sum_le_sum ?_
      intro j hj
      have hyoung : x i * y j ≤ x i ^ p / p + y j ^ q / q :=
        Real.young_inequality_of_nonneg (hx i) (hy j) hpq
      exact mul_le_mul_of_nonneg_right hyoung (hc i j)
    _ = (∑ i, ∑ j, (x i ^ p / p) * c i j) + (∑ i, ∑ j, (y j ^ q / q) * c i j) := by
      simp [add_mul, Finset.sum_add_distrib]
    _ = (∑ i, (x i ^ p / p) * (∑ j, c i j)) + (∑ j, (y j ^ q / q) * (∑ i, c i j)) := by
      have hxpart : (∑ i, ∑ j, (x i ^ p / p) * c i j) = ∑ i, (x i ^ p / p) * (∑ j, c i j) := by
        simp [Finset.mul_sum]
      have hypart : (∑ i, ∑ j, (y j ^ q / q) * c i j) = ∑ j, (y j ^ q / q) * (∑ i, c i j) := by
        calc
          (∑ i, ∑ j, (y j ^ q / q) * c i j) = ∑ j, ∑ i, (y j ^ q / q) * c i j := by
            rw [Finset.sum_comm]
          _ = ∑ j, (y j ^ q / q) * (∑ i, c i j) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [Finset.mul_sum]
      simp [hxpart, hypart]
    _ = (∑ i, x i ^ p / p) + (∑ j, y j ^ q / q) := by
      simp [hrow, hcol]
    _ = (∑ i, x i ^ p) / p + (∑ j, y j ^ q) / q := by
      simp [div_eq_mul_inv, Finset.sum_mul]
