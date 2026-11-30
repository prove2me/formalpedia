-- Prove2me | Theorems.hex_0f.hex_89.Thm_QEC_Bounds_BPTCommutingProjectorModel_productBlockRegrouping_apply_tmul_tmul
-- name    : QEC.Bounds.BPTCommutingProjectorModel.productBlockRegrouping_apply_tmul_tmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T16:29:31.686249+00:00
-- url     : https://prove2.me/theorems/0f894770-d912-46e4-8b77-2507066e510f
-- title:
--   BPTCommuting Projector Model: product Block Regrouping apply tmul tmul
-- statement:
--   The BPTCommuting Projector Model construction uses the product Block Regrouping apply tmul tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/Joint/Regrouping.lean#L63-L74
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/Joint/Regrouping.lean#L63-L74

import Definitions.hex_13.hex_44.Def_QEC_Bounds_BPTDisentangling_Joint_ActiveTransport
import Definitions.hex_c2.hex_86.Def_QEC_Bounds_BPTDisentangling_Joint_Regrouping
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]

theorem QEC.Bounds.BPTCommutingProjectorModel.productBlockRegrouping_apply_tmul_tmul
    {A W N X D : Type u}
    [NormedAddCommGroup A] [InnerProductSpace Complex A] [Semantics.FiniteQuantumSystem A]
    [NormedAddCommGroup W] [InnerProductSpace Complex W] [Semantics.FiniteQuantumSystem W]
    [NormedAddCommGroup N] [InnerProductSpace Complex N] [Semantics.FiniteQuantumSystem N]
    [NormedAddCommGroup X] [InnerProductSpace Complex X] [Semantics.FiniteQuantumSystem X]
    [NormedAddCommGroup D] [InnerProductSpace Complex D] [Semantics.FiniteQuantumSystem D]
    (phi : Semantics.CompositeSystem A W) (n : N) (x : X) (d : D) :
    productBlockRegrouping
      ((phi ⊗ₜ[Complex] (n ⊗ₜ[Complex] x)) ⊗ₜ[Complex] d) =
      (phi ⊗ₜ[Complex] n) ⊗ₜ[Complex] (x ⊗ₜ[Complex] d) := by sorry

attribute [defeq] QEC.Bounds.BPTCommutingProjectorModel.productBlockRegrouping_apply_tmul_tmul
