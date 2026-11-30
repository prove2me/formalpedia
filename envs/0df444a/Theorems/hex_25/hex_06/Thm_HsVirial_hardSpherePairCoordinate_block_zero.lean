-- Prove2me | Theorems.hex_25.hex_06.Thm_HsVirial_hardSpherePairCoordinate_block_zero
-- name    : HsVirial.hardSpherePairCoordinate_block_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:00.862714+00:00
-- url     : https://prove2.me/theorems/25066432-cbdf-5fdb-b054-faff3907d2a1
-- title:
--   Hs Virial: hard Sphere Pair Coordinate block zero
-- statement:
--   The Hs Virial construction uses the hard Sphere Pair Coordinate block zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L425-L431
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L425-L431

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

theorem HsVirial.hardSpherePairCoordinate_block_zero (p : HSPosition 3 × HSPosition 3) :
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => hardSpherePairCoordinateEquiv p (0, a)) = p.1 := by sorry
