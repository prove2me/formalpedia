-- Prove2me | Theorems.hex_02.hex_ea.Thm_Auto_aux_reduction_rho_l1_bound
-- name    : Auto.aux_reduction_rho_l1_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:31.399083+00:00
-- url     : https://prove2.me/theorems/02ea1174-6a42-5ea9-9e01-75e1fbe9b2a5
-- title:
--   Auto: aux reduction rho l1 bound
-- statement:
--   The `L¹` mass estimate for the reduction rho kernel used in `nReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5748-L5803
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5748-L5803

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

theorem Auto.aux_reduction_rho_l1_bound {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (j : ℤ) :
    (∫ x : ℝ, |rhoKernel n D.a h j x|) ≤ 4 * C_rhoKernelsReduction := by sorry
