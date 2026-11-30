-- Prove2me | Theorems.hex_3c.hex_e5.Thm_Auto_aux_fin_telescope
-- name    : Auto.aux_fin_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:03:33.857114+00:00
-- url     : https://prove2.me/theorems/3ce53fd1-1326-5465-a423-04212eaad914
-- title:
--   Auto: aux fin telescope
-- statement:
--   The finite-coordinate form of the sandwich-product telescope.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L593-L635
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L593-L635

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

theorem Auto.aux_fin_telescope {k : ℕ} (a b : Fin k → ℝ) :
    (∑ i : Fin k,
      (∏ m ∈ Finset.univ.filter (fun m => m < i), b m) * (a i - b i) *
        ∏ m ∈ Finset.univ.filter (fun m => i < m), a m) =
      (∏ m, a m) - ∏ m, b m := by sorry
