-- Prove2me | solution 1 for SYK.thermalDensity_isDensityMatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:06:51.803315+00:00
-- url     : https://prove2.me/submissions/a9add405-190b-4749-b7ee-6a6a2574bbcf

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
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_0e.hex_c4.Thm_SYK_gibbsOperator_posDef
public import Theorems.hex_d7.hex_45.Thm_SYK_partitionFunction_im_eq_zero
public import Theorems.hex_ed.hex_25.Thm_SYK_partitionFunction_pos
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
namespace SYK
section FiniteDimensionalGibbs
variable {d : Type*} [Fintype d] [DecidableEq d]
section PhysicalGibbs
private theorem partitionFunction_eq_ofReal_re (β : NNReal) {H : Matrix d d ℂ}
    (hH : star H = H) :
    ((partitionFunction (β : ℂ) H).re : ℂ) = partitionFunction (β : ℂ) H := by
  apply Complex.ext
  · simp
  · simp [partitionFunction_im_eq_zero β hH]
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
theorem _root_.solution [Nonempty d] (β : NNReal)
    {H : Matrix d d ℂ} (hH : star H = H) :
    IsDensityMatrix (thermalDensity β H) := by
  have hZ : 0 < (partitionFunction (β : ℂ) H).re :=
    partitionFunction_pos β hH
  constructor
  · exact ((gibbsOperator_posDef β hH).smul (inv_pos.mpr hZ)).posSemidef
  · rw [thermalDensity, Matrix.trace_smul]
    change (((partitionFunction (β : ℂ) H).re⁻¹ : ℝ) : ℂ) *
        partitionFunction (β : ℂ) H = 1
    have hreal := partitionFunction_eq_ofReal_re β hH
    rw [← hreal]
    simp only [Complex.ofReal_re]
    simp [ne_of_gt hZ]
end SYK
