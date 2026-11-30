-- Prove2me | Theorems.hex_16.hex_53.Thm_Auto_aux_abs_sinc_le_inv_abs
-- name    : Auto.aux_abs_sinc_le_inv_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:09:59.474839+00:00
-- url     : https://prove2.me/theorems/1653c9d5-0e41-5218-8564-d7e42ca1a9be
-- title:
--   Auto: aux abs sinc le inv abs
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   is the elementary inverse-absolute-value decay of sinc away from zero.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1688-L1694
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1688-L1694

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_abs_sinc_le_inv_abs {t : ℝ} (ht : t ≠ 0) :
    |Real.sinc t| ≤ |t|⁻¹ := by sorry
