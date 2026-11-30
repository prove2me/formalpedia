-- Prove2me | Theorems.hex_29.hex_bb.Thm_Auto_thetaTOffcenter_one_small
-- name    : Auto.thetaTOffcenter_one_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:03.853379+00:00
-- url     : https://prove2.me/theorems/29bbada0-c994-5396-96a4-634b747942db
-- title:
--   Auto: theta TOffcenter one small
-- statement:
--   The Auto construction uses the theta TOffcenter one small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L485-L562
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L485-L562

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

theorem Auto.thetaTOffcenter_one_small (R v w : ℝ) (hR : 0 < R) (hRtwo : 2 ≤ R)
    (hv : ¬ 3 * R ≤ |v|) (hw : 3 * R ≤ |w|) :
    Real.rpow R (-(1 / 2 : ℝ)) *
        ∫ t : ℝ in Set.Icc 1 2,
          bracketBump (v - t * R) ^ 2 * bracketBump (w - t * R) ^ 2 ≤
      126 * (Real.rpow (bracketBump v) (3 / 2 : ℝ) *
        Real.rpow (bracketBump w) (3 / 2 : ℝ)) := by sorry
