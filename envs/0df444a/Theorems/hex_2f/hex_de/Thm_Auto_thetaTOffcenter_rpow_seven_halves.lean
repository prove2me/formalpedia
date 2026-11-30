-- Prove2me | Theorems.hex_2f.hex_de.Thm_Auto_thetaTOffcenter_rpow_seven_halves
-- name    : Auto.thetaTOffcenter_rpow_seven_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:51.351108+00:00
-- url     : https://prove2.me/theorems/2fdeab7b-b153-589b-b47f-c4520607401d
-- title:
--   Auto: theta TOffcenter rpow seven halves
-- statement:
--   The Auto construction uses the theta TOffcenter rpow seven halves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L435-L447
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L435-L447

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section

theorem Auto.thetaTOffcenter_rpow_seven_halves :
    Real.rpow (7 / 2 : ℝ) (3 / 2 : ℝ) ≤ 7 := by sorry
