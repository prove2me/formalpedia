-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:17:32.168756+00:00
-- url     : https://prove2.me/submissions/a59b56b6-2bad-4589-ad79-c7b6a1a385cb

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (c : Int) (p : List Int) (x : Int) :
    evalPoly (polyScale c p) x = c * evalPoly p x := by
  induction p with
  | nil => simp [polyScale, evalPoly]
  | cons a p ih =>
    simp only [polyScale, evalPoly, ih, Int.mul_add]
    have t : x * (c * evalPoly p x) = c * (x * evalPoly p x) := by ac_rfl
    rw [t]
