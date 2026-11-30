-- Prove2me | Theorems.hex_04.hex_33.Thm_Auto_aux_phiJ_ann3_subset_interior_ann4
-- name    : Auto.aux_phiJ_ann3_subset_interior_ann4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:57:49.538982+00:00
-- url     : https://prove2.me/theorems/0433f567-8b1b-5aff-adbd-617923ab7483
-- title:
--   Auto: aux phi J ann3 subset interior ann4
-- statement:
--   The Auto construction uses the aux phi J ann3 subset interior ann4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2342-L2357
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2342-L2357

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_phiJ_ann3_subset_interior_ann4 :
    Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) ⊆
      interior (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 4)) := by sorry
