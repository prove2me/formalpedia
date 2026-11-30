-- Prove2me | Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
-- name    : SYK.CLT.partitionFunction_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:01:52.870318+00:00
-- url     : https://prove2.me/theorems/2982f688-26ef-561d-a78f-11178a067ea2
-- title:
--   CLT: partition Function zero
-- statement:
--   The CLT construction uses the partition Function zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L206-L209
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L206-L209

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.partitionFunction_zero


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem SYK.CLT.partitionFunction_zero [Nonempty d] (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ))
    (g : CouplingSpace P.N P.q) : partitionFunction P M 0 g = 1 := by sorry
