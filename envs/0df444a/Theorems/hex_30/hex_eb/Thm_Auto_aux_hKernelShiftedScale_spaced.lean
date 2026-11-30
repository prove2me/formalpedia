-- Prove2me | Theorems.hex_30.hex_eb.Thm_Auto_aux_hKernelShiftedScale_spaced
-- name    : Auto.aux_hKernelShiftedScale_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:20:12.457293+00:00
-- url     : https://prove2.me/theorems/30eb47c5-e2df-549d-8949-f3657a614f81
-- title:
--   Auto: aux h Kernel Shifted Scale spaced
-- statement:
--   This auxiliary theorem verifies that every shifted scale used in the six-term multiset
--   remains multiplicatively spaced.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1194-L1199
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1194-L1199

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

theorem Auto.aux_hKernelShiftedScale_spaced {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (m r : Fin 2) : SpacedSequence (aux_hKernelShiftedScale γ i m r) := by sorry
