-- Prove2me | solution 2 for DiamondRigidity.gridLt_setCoord
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:43:02.338953+00:00
-- url     : https://prove2.me/submissions/0425d81e-c7a1-4175-bd35-846516359096

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T
import Theorems.hex_79.hex_ba.Thm_DiamondRigidity_gridLe_setCoord
import Theorems.hex_a6.hex_b9.Thm_DiamondRigidity_setCoord_self

open DiamondRigidity DiamondRigidity.Poset

theorem solution {n : Nat} (x : GridPt n) (i : Fin n) {r : Nat}
    (hr : x i < r) : (gridPoset n).lt x (setCoord x i r) := by
  refine ⟨gridLe_setCoord x i (Nat.le_of_lt hr), ?_⟩
  intro heq
  have h1 : x i = setCoord x i r i := congrArg (fun f => f i) heq
  rw [setCoord_self] at h1
  omega
