-- Prove2me | Theorems.hex_02.hex_e8.Thm_HsVirial_measurePreserving_hardSphereReindexedBlockCoordinateEquiv
-- name    : HsVirial.measurePreserving_hardSphereReindexedBlockCoordinateEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:51.590549+00:00
-- url     : https://prove2.me/theorems/02e8e629-3775-5743-ae98-549710cd269d
-- title:
--   Hs Virial: measure Preserving hard Sphere Reindexed Block Coordinate Equiv
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Reindexed Block Coordinate Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L894-L912
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L894-L912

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

theorem HsVirial.measurePreserving_hardSphereReindexedBlockCoordinateEquiv
    {n m q : Nat} (e : Fin (m * 2 + q) ≃ Fin n) :
    MeasurePreserving (hardSphereReindexedBlockCoordinateEquiv e)
      (volume : Measure (Fin n → HSPosition 3))
      (volume : Measure ((Fin m → (HSPosition 3 × HSPosition 3)) ×
        (Fin q → HSPosition 3))) := by sorry
