-- Prove2me | solution 2 for RechtReComplete45.evalPoly_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:02:27.463288+00:00
-- url     : https://prove2.me/submissions/056d0806-100d-4961-9144-b9489951e75c

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (cs : List Int) (y : Int) (hy : y ≥ 0)
    (hcs : ∀ c ∈ cs, c ≥ 0) : evalPoly cs y ≥ 0 := by
  induction cs with
  | nil => simp [evalPoly]
  | cons a rest ih =>
    simp only [evalPoly]
    have ha := hcs a (List.mem_cons_self ..)
    have hr := ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc))
    have := Int.mul_nonneg hy hr
    omega
