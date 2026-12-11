-- Prove2me | solution 1 for DiamondRigidity.gridLt_setCoord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:42:47.724473+00:00
-- url     : https://prove2.me/submissions/7f410a99-b442-4b4e-affa-fe1199624852

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution {n : Nat} (x : GridPt n) (i : Fin n) {r : Nat}
    (hr : x i < r) : (gridPoset n).lt x (setCoord x i r) := by
  refine ⟨?_, ?_⟩
  · intro j
    show x j ≤ setCoord x i r j
    unfold setCoord
    by_cases h : j.val = i.val
    · have : j = i := Fin.ext h
      subst this; simp; omega
    · simp [h]
  · intro h
    have := congrFun h i
    simp [setCoord] at this
    omega
