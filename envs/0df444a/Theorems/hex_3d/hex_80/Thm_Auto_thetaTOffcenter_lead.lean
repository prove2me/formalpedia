-- Prove2me | Theorems.hex_3d.hex_80.Thm_Auto_thetaTOffcenter_lead
-- name    : Auto.thetaTOffcenter_lead
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:05.083663+00:00
-- url     : https://prove2.me/theorems/3d807715-3027-4ed7-97c1-b7241b307cc6
-- title:
--   Auto: theta TOffcenter lead
-- statement:
--   The Auto construction uses the theta TOffcenter lead property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L402-L413
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L402-L413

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

theorem Auto.thetaTOffcenter_lead (k : ℤ) :
    Real.rpow 2 ((k : ℝ) / 2) =
      Real.rpow ((2 : ℝ) ^ (-k)) (-(1 / 2 : ℝ)) := by sorry
