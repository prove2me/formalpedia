-- Prove2me | solution 1 for HaarUnitaryCLM.continuous_unitaryConj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:54:47.397393+00:00
-- url     : https://prove2.me/submissions/8e39b930-5d5c-4e38-af39-1199fce02470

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
variable {ℋ : Type u} [Qudit ℋ]
namespace HaarUnitaryCLM
theorem _root_.solution (X : B ℋ) :
    Continuous (fun u : unitary (B ℋ) =>
      (u : B ℋ) * X * star (u : B ℋ)) := by
  exact ((continuous_subtype_val.mul continuous_const).mul
    (continuous_star.comp continuous_subtype_val))
end HaarUnitaryCLM
