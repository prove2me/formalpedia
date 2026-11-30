-- Prove2me | Theorems.hex_0c.hex_30.Thm_Auto_aux_rho_constant_dominates_mean
-- name    : Auto.aux_rho_constant_dominates_mean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:01.968131+00:00
-- url     : https://prove2.me/theorems/0c304ada-5474-57b7-aede-5ab87afa12de
-- title:
--   Auto: aux rho constant dominates mean
-- statement:
--   The Auto construction uses the aux rho constant dominates mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L239-L253
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L239-L253

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_rho_constant_dominates_mean :
    2 * Real.pi * ((2 : ℝ) ^ 18 * C_meanFourScaleGaussianKernel 2) ≤
      C_rhoKernelsReduction := by sorry
