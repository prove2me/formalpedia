-- Prove2me | Theorems.hex_40.hex_23.Thm_HsVirial_hardSphereProductBallRegion_volume
-- name    : HsVirial.hardSphereProductBallRegion_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:20.196355+00:00
-- url     : https://prove2.me/theorems/402385a3-b26b-575d-89f6-3befb4eb813a
-- title:
--   Hs Virial: hard Sphere Product Ball Region volume
-- statement:
--   The Hs Virial construction uses the hard Sphere Product Ball Region volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereGeometry.lean#L113-L125
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereGeometry.lean#L113-L125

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

theorem HsVirial.hardSphereProductBallRegion_volume (n : Nat) :
    (volume : Measure (Fin n → HSPosition 3)).real
        (hardSphereProductBallRegion n) = hardSphereKappa ^ n := by sorry
