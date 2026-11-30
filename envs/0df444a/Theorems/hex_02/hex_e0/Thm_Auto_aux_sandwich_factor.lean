-- Prove2me | Theorems.hex_02.hex_e0.Thm_Auto_aux_sandwich_factor
-- name    : Auto.aux_sandwich_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:47:00.276226+00:00
-- url     : https://prove2.me/theorems/02e0ff2d-d549-5f19-bdd1-359db9dff2b2
-- title:
--   Auto: aux sandwich factor
-- statement:
--   The Auto construction uses the aux sandwich factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L911-L927
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L911-L927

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

theorem Auto.aux_sandwich_factor {k : ℕ} (i : Fin k) (a b c : Fin k → ℝ) :
    (∏ m, if m < i then a m else if i < m then b m else c m) =
      (∏ m ∈ Finset.univ.filter (fun m => m < i), a m) * c i *
        ∏ m ∈ Finset.univ.filter (fun m => i < m), b m := by sorry
