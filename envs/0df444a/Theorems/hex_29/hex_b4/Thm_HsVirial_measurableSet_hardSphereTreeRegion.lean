-- Prove2me | Theorems.hex_29.hex_b4.Thm_HsVirial_measurableSet_hardSphereTreeRegion
-- name    : HsVirial.measurableSet_hardSphereTreeRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:16.011673+00:00
-- url     : https://prove2.me/theorems/29b4d3bf-4376-5381-b58d-6fbc6d2aa04b
-- title:
--   Hs Virial: measurable Set hard Sphere Tree Region
-- statement:
--   The Hs Virial construction uses the measurable Set hard Sphere Tree Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L202-L212
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L202-L212

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_4c.hex_4d.Def_HardSphereFork
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurableSet_hardSphereTreeRegion {k : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) :
    MeasurableSet (hardSphereTreeRegion T) := by sorry
