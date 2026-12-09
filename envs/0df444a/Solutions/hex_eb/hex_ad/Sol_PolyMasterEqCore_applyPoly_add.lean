-- Prove2me | solution 1 for PolyMasterEqCore.applyPoly_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:02:06.324739+00:00
-- url     : https://prove2.me/submissions/ea110d33-7195-4096-87fc-b75995fc78f6

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA

open PolyMasterEqCore

theorem solution (p q : List Int) (E : Nat → Int) (t : Nat) :
    applyPoly (polyAdd p q) E t = applyPoly p E t + applyPoly q E t := by
  induction p generalizing q t with
  | nil => unfold polyAdd applyPoly; omega
  | cons a ps ih =>
    cases q with
    | nil => unfold polyAdd applyPoly; omega
    | cons b qs =>
      unfold polyAdd applyPoly
      rw [ih qs (t + 1), Int.add_mul]
      omega
