-- Prove2me | Theorems.hex_21.hex_49.Thm_HsVirial_measurableSet_hardSphereBlockBallRegion
-- name    : HsVirial.measurableSet_hardSphereBlockBallRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:15.281812+00:00
-- url     : https://prove2.me/theorems/2149d874-ff96-57e0-aec7-e7c1459adab8
-- title:
--   Hs Virial: measurable Set hard Sphere Block Ball Region
-- statement:
--   The Hs Virial construction uses the measurable Set hard Sphere Block Ball Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L271-L275
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L271-L275

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurableSet_hardSphereBlockBallRegion (n : Nat) :
    MeasurableSet (hardSphereBlockBallRegion n) := by sorry
