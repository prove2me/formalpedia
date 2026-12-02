-- Prove2me | Theorems.hex_36.hex_ad.Thm_Besicovitch_ball_disjoint_of_le_setEDist_toReal
-- name    : Besicovitch.ball_disjoint_of_le_setEDist_toReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:24.524982+00:00
-- url     : https://prove2.me/theorems/36ad1fbe-8b44-5df9-ac13-d6fdd519e5bd
-- title:
--   Besicovitch: ball disjoint of le set EDist to Real
-- statement:
--   A ball whose radius is at most the set distance misses the opposite set.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L67-L74
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L67-L74

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}

theorem Besicovitch.ball_disjoint_of_le_setEDist_toReal {Y : Type*} [PseudoMetricSpace Y]
    {u v : Set Y} (hu : u.Nonempty) (hv : v.Nonempty) {x : Y} (hx : x ∈ u)
    {r : ℝ} (hr : r ≤ (setEDist u v).toReal) : Disjoint (Metric.ball x r) v := by sorry
