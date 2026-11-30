-- Prove2me | Theorems.hex_0a.hex_5d.Thm_Annulus_volume_finalHole_le
-- name    : Annulus.volume_finalHole_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:15:17.627395+00:00
-- url     : https://prove2.me/theorems/0a5dea90-05d6-4790-afa2-db62e5377b61
-- title:
--   Annulus: volume final Hole le
-- statement:
--   Deleting the planks of `m` pairs enlarges the hole by at most `4 w m`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L118-L135
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L118-L135

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
open Classical

theorem Annulus.volume_finalHole_le (P : ι → Plank) {w : ℝ} (hw0 : 0 ≤ w) (hw : EqualWidth P w)
    (pairs : Finset (ι × ι)) :
    volume (finalHole P pairs) ≤ volume (holeF P) + ENNReal.ofReal (4 * w * pairs.card) := by sorry
