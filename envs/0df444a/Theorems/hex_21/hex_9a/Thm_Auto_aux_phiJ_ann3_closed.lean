-- Prove2me | Theorems.hex_21.hex_9a.Thm_Auto_aux_phiJ_ann3_closed
-- name    : Auto.aux_phiJ_ann3_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:57:09.406053+00:00
-- url     : https://prove2.me/theorems/219a263d-1a27-5649-8c98-30c28897db2c
-- title:
--   Auto: aux phi J ann3 closed
-- statement:
--   The Auto construction uses the aux phi J ann3 closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2336-L2340
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2336-L2340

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

theorem Auto.aux_phiJ_ann3_closed :
    IsClosed (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)) := by sorry
