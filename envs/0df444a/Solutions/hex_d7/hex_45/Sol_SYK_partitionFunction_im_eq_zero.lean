-- Prove2me | solution 1 for SYK.partitionFunction_im_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:59:02.564527+00:00
-- url     : https://prove2.me/submissions/ab3b79a9-477c-472d-bcd9-3de2517ee1ef

module
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Theorems.hex_0e.hex_c4.Thm_SYK_gibbsOperator_posDef
section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
namespace SYK
section FiniteDimensionalGibbs
variable {d : Type*} [Fintype d] [DecidableEq d]
section PhysicalGibbs
private theorem partitionFunction_star_eq (β : NNReal) {H : Matrix d d ℂ}
    (hH : star H = H) :
    star (partitionFunction (β : ℂ) H) = partitionFunction (β : ℂ) H := by
  have hG : star (gibbsOperator (β : ℂ) H) = gibbsOperator (β : ℂ) H :=
    (gibbsOperator_posDef β hH).isHermitian.eq
  change star (Matrix.trace (gibbsOperator β H)) =
    Matrix.trace (gibbsOperator β H)
  rw [← Matrix.trace_conjTranspose]
  change Matrix.trace (star (gibbsOperator β H)) = _
  rw [hG]
end PhysicalGibbs
section TraceExponentialDerivative
variable {d : Type*} [Fintype d] [DecidableEq d]
end TraceExponentialDerivative
end FiniteDimensionalGibbs
end SYK
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open SYK
variable {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK
theorem _root_.solution (β : NNReal) {H : Matrix d d ℂ}
    (hH : star H = H) : (partitionFunction (β : ℂ) H).im = 0 :=
  Complex.conj_eq_iff_im.mp (partitionFunction_star_eq β hH)
end SYK
