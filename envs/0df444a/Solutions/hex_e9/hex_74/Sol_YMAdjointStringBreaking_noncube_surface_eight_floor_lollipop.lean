-- Prove2me | solution 1 for YMAdjointStringBreaking.noncube_surface_eight_floor_lollipop
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:28:12.644315+00:00
-- url     : https://prove2.me/submissions/5ab247a6-5c65-4ad6-a128-e30a68bbd12e

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem solution (y0 y1 : Nat)
    (h0 : 2 <= y0) (h1 : 2 <= y1) : 8 <= 5 + y0 + y1 := by
  have h9 : 9 <= 5 + y0 + y1 := Nat.add_le_add (Nat.add_le_add_left h0 5) h1
  exact Nat.le_trans (Nat.le_succ 8) h9
