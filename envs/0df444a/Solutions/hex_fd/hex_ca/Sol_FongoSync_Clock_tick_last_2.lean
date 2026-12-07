-- Prove2me | solution 2 for FongoSync.Clock.tick_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:44.769576+00:00
-- url     : https://prove2.me/submissions/5b9af6c3-3765-4db5-a1c3-a2aaa6781686

import Definitions.hex_73.hex_02.Def_FongoSync_Clock
set_option autoImplicit false
open FongoSync
theorem solution (c : Clock) (wall : Nat) : (c.tick wall).2.last = (c.tick wall).1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
