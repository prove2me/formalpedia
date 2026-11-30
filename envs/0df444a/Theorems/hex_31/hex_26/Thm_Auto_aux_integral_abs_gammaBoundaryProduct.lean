-- Prove2me | Theorems.hex_31.hex_26.Thm_Auto_aux_integral_abs_gammaBoundaryProduct
-- name    : Auto.aux_integral_abs_gammaBoundaryProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:09:50.459374+00:00
-- url     : https://prove2.me/theorems/3126546b-073e-4fb2-bdc0-8ccbb05d829d
-- title:
--   Auto: aux integral abs gamma Boundary Product
-- statement:
--   The boundary Gaussian product has absolute integral one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L806-L828
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L806-L828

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

theorem Auto.aux_integral_abs_gammaBoundaryProduct {n : ℕ} (γ : GeometricParameters n) (j : ℤ) :
    (∫ y, |aux_gammaBoundaryProduct γ j y|) = 1 := by sorry
