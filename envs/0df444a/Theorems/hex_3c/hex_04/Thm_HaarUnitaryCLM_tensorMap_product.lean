-- Prove2me | Theorems.hex_3c.hex_04.Thm_HaarUnitaryCLM_tensorMap_product
-- name    : HaarUnitaryCLM.tensorMap_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:44:46.564183+00:00
-- url     : https://prove2.me/theorems/3c04dc71-9b22-5c94-a7a5-abdf695b6543
-- title:
--   Haar Unitary CLM: tensor Map product
-- statement:
--   The Haar Unitary CLM construction uses the tensor Map product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L151-L159
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L151-L159

import Mathlib.Algebra.Central.Basic
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_d4.hex_ed.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction_IntegralJensen
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
set_option autoImplicit true
open QuantumState QuantumChannel TensorCFC
open MeasureTheory MeasureTheory.Measure
open GeneralizedPerspectiveFunction
open scoped ComplexOrder TensorProduct
open HaarUnitaryCLM
universe u
variable {ℋ₁ : Type u} {ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂]

theorem HaarUnitaryCLM.tensorMap_product (A : ℋ₁ →L[ℂ] ℋ₁) (B : ℋ₂ →L[ℂ] ℋ₂) :
    tensorMap A B =
      rTensorContinuousStarAlgHom (ℋ₂ := ℋ₂) A *
        lTensorContinuousStarAlgHom (ℋ₁ := ℋ₁) B := by sorry
