-- Prove2me | Theorems.hex_13.hex_d2.Thm_SYK_CLT_normalizedHamiltonian_trace_eq_zero
-- name    : SYK.CLT.normalizedHamiltonian_trace_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:01:55.923256+00:00
-- url     : https://prove2.me/theorems/13d2808d-babe-5404-a11b-278fe8129259
-- title:
--   CLT: normalized Hamiltonian trace eq zero
-- statement:
--   The Gaussian Hamiltonian is trace zero for every coupling vector.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L144-L150
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L144-L150

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem SYK.CLT.normalizedHamiltonian_trace_eq_zero (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ))
    (g : CouplingSpace P.N P.q) :
    Matrix.trace (normalizedHamiltonian P M g) = 0 := by sorry
