-- Prove2me | Theorems.hex_01.hex_15.Thm_Auto_aux_phiJ_profile_eq_one_of_abs_le_half
-- name    : Auto.aux_phiJ_profile_eq_one_of_abs_le_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:45:06.601409+00:00
-- url     : https://prove2.me/theorems/01159b39-2b42-50d0-8e42-07d4de64c98b
-- title:
--   Auto: aux phi J profile eq one of abs le half
-- statement:
--   The Auto construction uses the aux phi J profile eq one of abs le half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1537-L1540
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1537-L1540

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

theorem Auto.aux_phiJ_profile_eq_one_of_abs_le_half (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    aux_phiJ_profile phi x = 1 := by sorry
