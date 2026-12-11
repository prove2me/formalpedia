-- Prove2me | solution 3 for RechtReComplete45.evalPoly_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:31:58.738792+00:00
-- url     : https://prove2.me/submissions/65673400-3543-46d2-851e-9d8ca3379502

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution (cs : List Int) (y : Int) (hy : y ≥ 0)
    (hcs : ∀ c ∈ cs, c ≥ 0) : evalPoly cs y ≥ 0 := by
  induction cs with
  | nil => simp [evalPoly]
  | cons a rest ih =>
    simp only [evalPoly]
    have ha : a ≥ 0 := hcs a (List.mem_cons_self ..)
    have hrest : evalPoly rest y ≥ 0 := ih (fun c hc => hcs c (List.mem_cons_of_mem a hc))
    have hmul : y * evalPoly rest y ≥ 0 := Int.mul_nonneg hy hrest
    omega
