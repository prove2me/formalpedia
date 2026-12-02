-- Prove2me | solution 1 for TensorCFC.rpow_lTensor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:15.988887+00:00
-- url     : https://prove2.me/submissions/a7335448-d6f0-469e-9e56-4acd397e5a9e

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Theorems.hex_4b.hex_51.Thm_TensorCFC_rpow_tensorProduct

set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
attribute [local instance] tensorCFCInst tensorNSCInst
namespace TensorCFC
theorem _root_.solution (B : L ℋ₂) (p : ℝ) (hB : 0 ≤ B) :
    CFC.rpow (lTensorStarAlgHom (ℋ₁ := ℋ₁) B) p =
      lTensorStarAlgHom (CFC.rpow B p) := by
  have h := rpow_tensorProduct (ℋ₁ := ℋ₁) 1 B p zero_le_one hB
  have hone : CFC.rpow (1 : L ℋ₁) p = 1 := by rw [CFC.rpow_eq_pow, CFC.one_rpow]
  rw [hone] at h
  exact h
end TensorCFC
