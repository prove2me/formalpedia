-- Prove2me | Theorems.hex_30.hex_28.Thm_HsVirial_measurePreserving_hardSpherePairDifferenceLinearMap
-- name    : HsVirial.measurePreserving_hardSpherePairDifferenceLinearMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:54.787841+00:00
-- url     : https://prove2.me/theorems/30283571-1cde-5451-89b4-00302945283f
-- title:
--   Hs Virial: measure Preserving hard Sphere Pair Difference Linear Map
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Pair Difference Linear Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L669-L672
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L669-L672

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

theorem HsVirial.measurePreserving_hardSpherePairDifferenceLinearMap :
    MeasurePreserving hardSpherePairDifferenceLinearMap := by sorry
