-- Prove2me | Theorems.hex_2e.hex_b7.Thm_Auto_aux_phiJ_thetaReal_deriv_bound_sharp
-- name    : Auto.aux_phiJ_thetaReal_deriv_bound_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:32:45.200836+00:00
-- url     : https://prove2.me/theorems/2eb7ccd1-a8fa-56db-a7ad-641877671ba6
-- title:
--   Auto: aux phi J theta Real deriv bound sharp
-- statement:
--   The Auto construction uses the aux phi J theta Real deriv bound sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1842-L1860
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1842-L1860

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

theorem Auto.aux_phiJ_thetaReal_deriv_bound_sharp (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (m : ℕ) (hm : m < 3) (xi : ℝ) :
    |iteratedDeriv m (aux_phiJ_thetaReal phi0 phi1) xi| ≤
      (2 : ℝ) ^ (5 * m + 1) * C_uniPair := by sorry
