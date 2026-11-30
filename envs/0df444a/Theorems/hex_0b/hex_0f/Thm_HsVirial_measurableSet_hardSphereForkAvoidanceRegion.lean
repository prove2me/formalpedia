-- Prove2me | Theorems.hex_0b.hex_0f.Thm_HsVirial_measurableSet_hardSphereForkAvoidanceRegion
-- name    : HsVirial.measurableSet_hardSphereForkAvoidanceRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:45:23.878126+00:00
-- url     : https://prove2.me/theorems/0b0f2a2a-db3b-5b40-aabb-a4467b18c0dc
-- title:
--   Hs Virial: measurable Set hard Sphere Fork Avoidance Region
-- statement:
--   The Hs Virial construction uses the measurable Set hard Sphere Fork Avoidance Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L88-L94
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L88-L94

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurableSet_hardSphereForkAvoidanceRegion {k : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) (P : Finset (HardSphereForkTriple k)) :
    MeasurableSet (hardSphereForkAvoidanceRegion T P) := by sorry
