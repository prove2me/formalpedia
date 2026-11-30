-- Prove2me | Theorems.hex_3e.hex_53.Thm_dist_projectToNet_le
-- name    : dist_projectToNet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:39.821269+00:00
-- url     : https://prove2.me/theorems/3e53d293-a69d-521c-bba1-3179be16016b
-- title:
--   dist project To Net le: dist project To Net le
-- statement:
--   Distance to projection is bounded by the scale.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L207-L210
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L207-L210

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem dist_projectToNet_le {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (ht : (dn.nets k).Nonempty) {x : A} (hx : x ∈ s) :
    dist x (projectToNet dn k ht x) ≤ dyadicScale D k := by sorry
