-- Prove2me | Theorems.hex_35.hex_53.Thm_HsVirial_hardSphereFreeParticleIndex_freeIndex
-- name    : HsVirial.hardSphereFreeParticleIndex_freeIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:24.671731+00:00
-- url     : https://prove2.me/theorems/3553818c-4cda-5472-9a5e-c9d43008ea56
-- title:
--   Hs Virial: hard Sphere Free Particle Index free Index
-- statement:
--   The Hs Virial construction uses the hard Sphere Free Particle Index free Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L103-L115
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L103-L115

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_ad.hex_08.Def_HardSphereTree
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereFreeParticleIndex_freeIndex {k : Nat} [NeZero k]
    (v : Fin k) (hv : v ≠ 0) :
    hardSphereFreeParticleIndex (hardSphereFreeIndex v hv) = v := by sorry
