-- Prove2me | Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
-- name    : HaarUnitaryCLM.traceOutLeft_toLinearMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:37.747166+00:00
-- url     : https://prove2.me/theorems/40c3df9b-5d21-521d-8847-546c7877c1a2
-- title:
--   Haar Unitary CLM: trace Out Left to Linear Map
-- statement:
--   The Haar Unitary CLM construction uses the trace Out Left to Linear Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L134-L137
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L134-L137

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

theorem HaarUnitaryCLM.traceOutLeft_toLinearMap
    (X : B (ℋ₁ ⊗[ℂ] ℋ₂)) :
    ((traceOutLeft X : B ℋ₂) : L ℋ₂) =
      QuantumChannel.traceOutLeft (X : L (ℋ₁ ⊗[ℂ] ℋ₂)) := by sorry

attribute [defeq] HaarUnitaryCLM.traceOutLeft_toLinearMap
