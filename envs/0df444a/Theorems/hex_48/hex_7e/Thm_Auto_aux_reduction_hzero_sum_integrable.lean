-- Prove2me | Theorems.hex_48.hex_7e.Thm_Auto_aux_reduction_hzero_sum_integrable
-- name    : Auto.aux_reduction_hzero_sum_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:58.100142+00:00
-- url     : https://prove2.me/theorems/487e3a17-37dc-5247-9cd6-e2dfe1087d83
-- title:
--   Auto: aux reduction hzero sum integrable
-- statement:
--   The finite sum of height-zero integrands is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4475-L4481
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4475-L4481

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

theorem Auto.aux_reduction_hzero_sum_integrable (D : ReductionData)
    (j : ℤ) (w0 w1 : ℝ) :
    Integrable (fun p : ℝ => ∑ q ∈ D.triples,
      aux_reduction_hzero_integrand D q j w0 w1 p) := by sorry
