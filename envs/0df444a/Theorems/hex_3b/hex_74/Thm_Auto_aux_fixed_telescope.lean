-- Prove2me | Theorems.hex_3b.hex_74.Thm_Auto_aux_fixed_telescope
-- name    : Auto.aux_fixed_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:16:21.477619+00:00
-- url     : https://prove2.me/theorems/3b74ada1-50ff-5591-9768-eecaf9f69d0a
-- title:
--   Auto: aux fixed telescope
-- statement:
--   A single sandwich sum telescopes to two Gaussian boundary products.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1270-L1278
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1270-L1278

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_fixed_telescope {n : ℕ} (γ : GeometricParameters n) (j : ℤ)
    (y : RealVector γ.k × RealVector γ.k) :
    (∑ i, sandwichKernel γ (gaussianDifference γ) i j y) =
      aux_gammaBoundaryProduct γ (j - 1) y - aux_gammaBoundaryProduct γ j y := by sorry
