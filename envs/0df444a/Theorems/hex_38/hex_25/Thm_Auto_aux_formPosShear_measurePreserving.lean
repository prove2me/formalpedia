-- Prove2me | Theorems.hex_38.hex_25.Thm_Auto_aux_formPosShear_measurePreserving
-- name    : Auto.aux_formPosShear_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:17:53.493302+00:00
-- url     : https://prove2.me/theorems/38254b83-cb67-52fb-86b6-afaa7cfe84c8
-- title:
--   Auto: aux form Pos Shear measure Preserving
-- statement:
--   The Auto construction uses the aux form Pos Shear measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L908-L944
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L908-L944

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

theorem Auto.aux_formPosShear_measurePreserving (d : ℕ) :
    MeasurePreserving (aux_formPosShear d) volume volume := by sorry
