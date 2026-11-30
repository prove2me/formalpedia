-- Prove2me | Theorems.hex_40.hex_de.Thm_Annulus_mem_cell_of_central
-- name    : Annulus.mem_cell_of_central
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:18.232128+00:00
-- url     : https://prove2.me/theorems/40de592f-000f-5fa1-9684-dd1c564f7a8f
-- title:
--   Annulus: mem cell of central
-- statement:
--   A point of the small disk satisfying the constraints of the central survivors belongs to
--   the cell.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L69-L93
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L69-L93

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*}
variable [Fintype ι]
omit [Fintype ι]

theorem Annulus.mem_cell_of_central (P : ι → Plank) {w r : ℝ} (hw : EqualWidth P w)
    (hwρ : w ≤ kRho / 1000) (hrρ : r ≤ kRho / 2000) {S A : Finset ι} {p0 : Plane}
    (hp0 : p0 ∈ cell P S A) (hp0r : ‖p0‖ ≤ r) {x : Plane} (hx : ‖x‖ < 5 / 100 * kRho)
    (hxc : ∀ k ∈ S, IsCentral (P k) → inner ℝ x (outN P A k) < outC P A k) :
    x ∈ cell P S A := by sorry
