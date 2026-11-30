-- Prove2me | Theorems.hex_22.hex_7e.Thm_dist_nearestInFinset_of_isENet
-- name    : dist_nearestInFinset_of_isENet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:49.070142+00:00
-- url     : https://prove2.me/theorems/227e4c9b-1db8-5300-bd83-3251c9a6a01a
-- title:
--   dist nearest In Finset of is ENet: dist nearest In Finset of is ENet
-- statement:
--   If t is an ε-net for s, the nearest point in t to any x ∈ s is within distance ε.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L175-L182
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L175-L182

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem dist_nearestInFinset_of_isENet {t : Finset A} {eps : ℝ} {s : Set A}
    (hnet : IsENet t eps s) (ht : t.Nonempty)
    {x : A} (hx : x ∈ s) :
    dist x (nearestInFinset t ht x) ≤ eps := by sorry
