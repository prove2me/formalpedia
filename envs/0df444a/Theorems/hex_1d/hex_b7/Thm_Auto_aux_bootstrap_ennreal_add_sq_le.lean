-- Prove2me | Theorems.hex_1d.hex_b7.Thm_Auto_aux_bootstrap_ennreal_add_sq_le
-- name    : Auto.aux_bootstrap_ennreal_add_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:59:18.927172+00:00
-- url     : https://prove2.me/theorems/1db7bc03-4a9a-55bd-a7ba-7dfe5b356a86
-- title:
--   Auto: aux bootstrap ennreal add sq le
-- statement:
--   The Auto construction uses the aux bootstrap ennreal add sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2634-L2649
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2634-L2649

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

theorem Auto.aux_bootstrap_ennreal_add_sq_le (u v : ℝ≥0∞) :
    (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by sorry
