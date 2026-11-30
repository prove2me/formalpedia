-- Prove2me | Theorems.hex_05.hex_1a.Thm_Annulus_isDenseDisk_pair
-- name    : Annulus.isDenseDisk_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:02.431128+00:00
-- url     : https://prove2.me/theorems/051aef07-2624-50be-badd-5b85a714e9e7
-- title:
--   Annulus: is Dense Disk pair
-- statement:
--   Criterion 1: two different planks overlapping near a point of a center line.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L69-L130
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L69-L130

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.isDenseDisk_pair (P : ι → Plank) {w : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    {iS iR : ι} (hne : iS ≠ iR) {z : Plane} (hz : z ∈ (P iS).centerLine) {ν : Plane}
    (hν : ‖ν‖ = 1) {o : ℝ}
    (hband : ∀ x : Plane, o ≤ inner ℝ x ν → inner ℝ x ν ≤ o + w / 2 → x ∈ (P iR).carrier)
    (hzo : |inner ℝ z ν - o| ≤ w / 8) (hD : ball z (w / 2) ⊆ unitDisk) :
    IsDenseDisk P kDelta z (w / 2) := by sorry
