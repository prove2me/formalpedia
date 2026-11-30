-- Prove2me | Theorems.hex_01.hex_0f.Thm_Auto_aux_sk_gammaGaussian_nonneg
-- name    : Auto.aux_sk_gammaGaussian_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:13:05.049743+00:00
-- url     : https://prove2.me/theorems/010fc9f1-765c-5ddf-876d-136c67d718fa
-- title:
--   Auto: aux sk gamma Gaussian nonneg
-- statement:
--   The Auto construction uses the aux sk gamma Gaussian nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1060-L1065
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1060-L1065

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

theorem Auto.aux_sk_gammaGaussian_nonneg {n : ℕ} (γ : GeometricParameters n)
    (a : Fin γ.k) (j : ℤ) (v : RealPlane) : 0 ≤ gammaGaussian γ a j v := by sorry
