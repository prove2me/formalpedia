-- Prove2me | Theorems.hex_0b.hex_20.Thm_HsVirial_hardSphereTreeRegion_volume_le_flatProductBallRegion
-- name    : HsVirial.hardSphereTreeRegion_volume_le_flatProductBallRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:02.705979+00:00
-- url     : https://prove2.me/theorems/0b20ca3e-d91e-532a-ae0c-50ad8b06dadb
-- title:
--   Hs Virial: hard Sphere Tree Region volume le flat Product Ball Region
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Region volume le flat Product Ball Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1058-L1081
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1058-L1081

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

theorem HsVirial.hardSphereTreeRegion_volume_le_flatProductBallRegion {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    (volume : Measure (HardSphereConfiguration k 3))
        (hardSphereTreeRegion T) ≤
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ))
        (hardSphereFlatProductBallRegion (k - 1)) := by sorry
