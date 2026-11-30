-- Prove2me | Theorems.hex_00.hex_71.Thm_HsVirial_measurePreserving_hardSphereBlockToPositionEquiv
-- name    : HsVirial.measurePreserving_hardSphereBlockToPositionEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:29.451405+00:00
-- url     : https://prove2.me/theorems/00719e66-9c01-526a-8270-af956e031650
-- title:
--   Hs Virial: measure Preserving hard Sphere Block To Position Equiv
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Block To Position Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L277-L295
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L277-L295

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

theorem HsVirial.measurePreserving_hardSphereBlockToPositionEquiv (n : Nat) :
    MeasurePreserving (hardSphereBlockToPositionEquiv n)
      (volume : Measure (Fin n → Fin 3 → ℝ))
      (volume : Measure (Fin n → HSPosition 3)) := by sorry
