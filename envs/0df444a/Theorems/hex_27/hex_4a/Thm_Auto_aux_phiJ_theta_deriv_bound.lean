-- Prove2me | Theorems.hex_27.hex_4a.Thm_Auto_aux_phiJ_theta_deriv_bound
-- name    : Auto.aux_phiJ_theta_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:23:40.48172+00:00
-- url     : https://prove2.me/theorems/274aae73-93b9-5604-b98b-4d4d567c54bc
-- title:
--   Auto: aux phi J theta deriv bound
-- statement:
--   The Auto construction uses the aux phi J theta deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1750-L1786
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1750-L1786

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

theorem Auto.aux_phiJ_theta_deriv_bound (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m (aux_phiJ_theta phi0 phi1) xi‖ ≤
      (2 : ℝ) ^ 12 * C_uniPair := by sorry
