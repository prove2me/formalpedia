-- Prove2me | Theorems.hex_2f.hex_2f.Thm_SYK_CLT_partitionFunction_eq_trace_div_card
-- name    : SYK.CLT.partitionFunction_eq_trace_div_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:10.332034+00:00
-- url     : https://prove2.me/theorems/2f2f3876-d288-5aef-aca0-5cf04830017a
-- title:
--   CLT: partition Function eq trace div card
-- statement:
--   Agreement with the shared partition function, which uses ordinary trace.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L218-L223
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L218-L223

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

theorem SYK.CLT.partitionFunction_eq_trace_div_card (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (z : ℂ)
    (g : CouplingSpace P.N P.q) :
    partitionFunction P M z g =
      SYK.partitionFunction z (normalizedHamiltonian P M g) / (Fintype.card d : ℂ) := by sorry
