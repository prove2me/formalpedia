-- Prove2me | Theorems.hex_43.hex_ff.Thm_Auto_aux_hKernelGaussianMultiset_valid
-- name    : Auto.aux_hKernelGaussianMultiset_valid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:20:07.224741+00:00
-- url     : https://prove2.me/theorems/43ffde3a-536d-5d29-927f-3d28a9d9a979
-- title:
--   Auto: aux h Kernel Gaussian Multiset valid
-- statement:
--   This auxiliary theorem verifies the distance-ball membership of every entry of the explicit
--   six-element multiset from the proof of the kernel Gaussian estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1575-L1633
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1575-L1633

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

theorem Auto.aux_hKernelGaussianMultiset_valid {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) :
    aux_ValidKernelGaussianPackage γ i (aux_hKernelGaussianMultiset γ i) := by sorry
