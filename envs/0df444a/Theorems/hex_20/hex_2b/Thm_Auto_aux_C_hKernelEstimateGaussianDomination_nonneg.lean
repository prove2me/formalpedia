-- Prove2me | Theorems.hex_20.hex_2b.Thm_Auto_aux_C_hKernelEstimateGaussianDomination_nonneg
-- name    : Auto.aux_C_hKernelEstimateGaussianDomination_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:23:58.607197+00:00
-- url     : https://prove2.me/theorems/202bc563-4a42-5d41-a2ac-c5bf92ea6a09
-- title:
--   Auto: aux C h Kernel Estimate Gaussian Domination nonneg
-- statement:
--   This auxiliary sign check is needed when combining the positive component estimates into
--   the kernel majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L430-L434
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L430-L434

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_C_hKernelEstimateGaussianDomination_nonneg :
    0 ≤ C_hKernelEstimateGaussianDomination := by sorry
