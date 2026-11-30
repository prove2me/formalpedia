-- Prove2me | Theorems.hex_11.hex_4c.Thm_Auto_aux_integral_product_gaussianRescale
-- name    : Auto.aux_integral_product_gaussianRescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:07:37.219072+00:00
-- url     : https://prove2.me/theorems/114c86f8-fba3-5211-9c9a-ff208fbbccc0
-- title:
--   Auto: aux integral product gaussian Rescale
-- statement:
--   The product of two normalized rescaled Gaussians has integral one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L647-L654
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L647-L654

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

theorem Auto.aux_integral_product_gaussianRescale (q : Fin 2 → ℝ)
    (hq : ∀ r, 0 < q r) :
    (∫ v : RealPlane,
      gaussianRescale (q 0) v.1 * gaussianRescale (q 1) v.2) = 1 := by sorry
