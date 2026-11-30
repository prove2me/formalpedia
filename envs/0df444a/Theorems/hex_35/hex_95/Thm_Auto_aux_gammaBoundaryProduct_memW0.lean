-- Prove2me | Theorems.hex_35.hex_95.Thm_Auto_aux_gammaBoundaryProduct_memW0
-- name    : Auto.aux_gammaBoundaryProduct_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:10:42.705133+00:00
-- url     : https://prove2.me/theorems/359540cd-240e-57b6-94d3-a795954196ce
-- title:
--   Auto: aux gamma Boundary Product mem W0
-- statement:
--   The gamma boundary product belongs to `W₀`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L831-L893
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L831-L893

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

theorem Auto.aux_gammaBoundaryProduct_memW0 {n : ℕ} (γ : GeometricParameters n) (j : ℤ) :
    MemW0 (aux_gammaBoundaryProduct γ j) := by sorry
