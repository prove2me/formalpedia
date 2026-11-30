-- Prove2me | Theorems.hex_00.hex_fb.Thm_dist_nearestInFinset_le
-- name    : dist_nearestInFinset_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:32.972378+00:00
-- url     : https://prove2.me/theorems/00fbcefd-b56b-53f7-9029-b460f5ca5c6c
-- title:
--   dist nearest In Finset le: dist nearest In Finset le
-- statement:
--   The distance to the nearest point is at most the distance to any point in t.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L167-L172
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L167-L172

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem dist_nearestInFinset_le (t : Finset A) (ht : t.Nonempty) (x : A) (y : A) (hy : y ∈ t) :
    dist x (nearestInFinset t ht x) ≤ dist x y := by sorry
