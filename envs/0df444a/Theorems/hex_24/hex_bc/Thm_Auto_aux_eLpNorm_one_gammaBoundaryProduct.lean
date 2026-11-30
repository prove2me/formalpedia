-- Prove2me | Theorems.hex_24.hex_bc.Thm_Auto_aux_eLpNorm_one_gammaBoundaryProduct
-- name    : Auto.aux_eLpNorm_one_gammaBoundaryProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:10:18.378695+00:00
-- url     : https://prove2.me/theorems/24bc2604-0535-4bb7-8fc0-130bdfbb425c
-- title:
--   Auto: aux e Lp Norm one gamma Boundary Product
-- statement:
--   The `L¹` norm of every gamma boundary product is one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L896-L909
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L896-L909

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

theorem Auto.aux_eLpNorm_one_gammaBoundaryProduct {n : ℕ} (γ : GeometricParameters n) (j : ℤ) :
    eLpNorm (aux_gammaBoundaryProduct γ j) 1 volume = 1 := by sorry
