-- Prove2me | Theorems.hex_40.hex_9d.Thm_Annulus_volume_hull_ge
-- name    : Annulus.volume_hull_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:37.911136+00:00
-- url     : https://prove2.me/theorems/409d4bbd-fab1-542d-ac22-d4917eaacf91
-- title:
--   Annulus: volume hull ge
-- statement:
--   `|K₀| ≥ 0.132 ρ² sin β`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L301-L319
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L301-L319

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.volume_hull_ge {P Q : Plank} (hP : |P.mid| ≤ 7 / 100 * kRho) (hQ : |Q.mid| ≤ 3 / 4 * kRho)
    {c : Plane} (hcP : c ∈ P.centerLine) (hcQ : c ∈ Q.centerLine)
    (hs : 0 < |inner ℝ (J P.n) Q.n|) :
    ENNReal.ofReal (132 / 1000 * kRho ^ 2 * |inner ℝ (J P.n) Q.n|) ≤ volume (hull P Q) := by sorry
