-- Prove2me | Theorems.hex_04.hex_60.Thm_Auto_aux_eLpNorm_one_sandwichKernel
-- name    : Auto.aux_eLpNorm_one_sandwichKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:10:49.008231+00:00
-- url     : https://prove2.me/theorems/04600c2b-959c-50a7-b3ed-4741787770e5
-- title:
--   Auto: aux e Lp Norm one sandwich Kernel
-- statement:
--   Inserting normalized Gaussian factors around a middle factor preserves its `L¹` norm.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1187-L1267
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1187-L1267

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

theorem Auto.aux_eLpNorm_one_sandwichKernel {n : ℕ} (γ : GeometricParameters n)
    (X : DoubleSequence γ.k) (i : Fin γ.k) (j : ℤ) (hX : Integrable (X i j)) :
    eLpNorm (sandwichKernel γ X i j) 1 volume = eLpNorm (X i j) 1 volume := by sorry
