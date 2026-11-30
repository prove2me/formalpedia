-- Prove2me | Theorems.hex_2f.hex_67.Thm_HsVirial_measurableSet_hardSphereProductBallRegion
-- name    : HsVirial.measurableSet_hardSphereProductBallRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:54.157284+00:00
-- url     : https://prove2.me/theorems/2f67cfa8-402a-54d5-b3a5-c76bb5211cef
-- title:
--   Hs Virial: measurable Set hard Sphere Product Ball Region
-- statement:
--   The Hs Virial construction uses the measurable Set hard Sphere Product Ball Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereGeometry.lean#L103-L111
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereGeometry.lean#L103-L111

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open intervalIntegral
open scoped Interval
noncomputable section

theorem HsVirial.measurableSet_hardSphereProductBallRegion (n : Nat) :
    MeasurableSet (hardSphereProductBallRegion n) := by sorry
