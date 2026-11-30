-- Prove2me | Theorems.hex_22.hex_ca.Thm_HsVirial_measurableSet_hardSphereForkPackingSeparatedRegion
-- name    : HsVirial.measurableSet_hardSphereForkPackingSeparatedRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:45:31.100609+00:00
-- url     : https://prove2.me/theorems/22ca66cb-cec6-574e-ad76-e1d00446a61c
-- title:
--   Hs Virial: measurable Set hard Sphere Fork Packing Separated Region
-- statement:
--   The Hs Virial construction uses the measurable Set hard Sphere Fork Packing Separated Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L178-L192
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L178-L192

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurableSet_hardSphereForkPackingSeparatedRegion {k : Nat} [NeZero k]
    (P : Finset (HardSphereForkTriple k)) :
    MeasurableSet (hardSphereForkPackingSeparatedRegion P) := by sorry
