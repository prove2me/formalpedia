-- Prove2me | Theorems.hex_01.hex_5a.Thm_Annulus_piece_unique
-- name    : Annulus.piece_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:39.127147+00:00
-- url     : https://prove2.me/theorems/015a2eeb-0ed0-5d0e-8378-747da475f99b
-- title:
--   Annulus: piece unique
-- statement:
--   Off the boundary lines, a point lies in at most one piece.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L120-L133
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L120-L133

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.piece_unique (Q : Plank) {w : ℝ} (hw : 0 < w) {x : Plane}
    (hx : ∀ j : ℕ, inner ℝ x Q.n ≠ Q.mid - nPieces Q w * w / 2 + j * w) {j j' : ℕ}
    (hj : x ∈ (piece Q hw j).carrier) (hj' : x ∈ (piece Q hw j').carrier) : j = j' := by sorry
