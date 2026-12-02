-- Prove2me | Theorems.hex_46.hex_e9.Thm_TensorCFC_tensorProduct_map_le_map_right
-- name    : TensorCFC.tensorProduct_map_le_map_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:08.064762+00:00
-- url     : https://prove2.me/theorems/46e96c48-602d-59fa-966d-221e2d8622eb
-- title:
--   Tensor CFC: tensor Product map le map right
-- statement:
--   Tensor product maps are monotone in the right factor when the left factor is nonnegative.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L494-L500
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L494-L500

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂]

theorem TensorCFC.tensorProduct_map_le_map_right
    (A : L ℋ₁) (hA : 0 ≤ A) {B D : L ℋ₂} (hBD : B ≤ D) :
    tensorMapRightₗ A B ≤ tensorMapRightₗ A D := by sorry
