-- Prove2me | Theorems.hex_3b.hex_17.Thm_SYK_logPartition_lipschitz
-- name    : SYK.logPartition_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:07:15.413131+00:00
-- url     : https://prove2.me/theorems/3b1708d6-5605-541d-9d37-06efab5b494f
-- title:
--   SYK: log Partition lipschitz
-- statement:
--   The SYK log-partition function is Lipschitz with the stated constant.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L265-L312
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L265-L312

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
public import Definitions.hex_76.hex_ec.Def_SYK_SuperConcentration_Main
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
open SYK
open GaussianConcentration

theorem SYK.logPartition_lipschitz
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ)) :
    LipschitzWith (logPartitionLipschitzConstant P β)
      (logPartition P β M) := by sorry
