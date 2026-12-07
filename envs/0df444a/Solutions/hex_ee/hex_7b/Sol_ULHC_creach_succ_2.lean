-- Prove2me | solution 2 for ULHC.creach_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:47:55.093041+00:00
-- url     : https://prove2.me/submissions/4c342635-9f2d-4732-8910-f4eaee5f4edb

import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
import Definitions.hex_96.hex_fd.Def_ULHC_Comp
set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {F : Finset Edge}
theorem solution (x : Pt) (k : ℕ) :
    creach F x (k + 1) = creach F x k ∪ (creach F x k).biUnion (fnbr F) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
