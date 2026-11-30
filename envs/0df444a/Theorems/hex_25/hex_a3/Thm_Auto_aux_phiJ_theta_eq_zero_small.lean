-- Prove2me | Theorems.hex_25.hex_a3.Thm_Auto_aux_phiJ_theta_eq_zero_small
-- name    : Auto.aux_phiJ_theta_eq_zero_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:54:14.146144+00:00
-- url     : https://prove2.me/theorems/25a39fcc-ac69-5313-bc3f-b5f16072dfb2
-- title:
--   Auto: aux phi J theta eq zero small
-- statement:
--   The Auto construction uses the aux phi J theta eq zero small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1551-L1567
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1551-L1567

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

theorem Auto.aux_phiJ_theta_eq_zero_small (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (xi : ℝ) (hxi : |xi| ≤ 1 / 64) :
    aux_phiJ_theta phi0 phi1 xi = 0 := by sorry
