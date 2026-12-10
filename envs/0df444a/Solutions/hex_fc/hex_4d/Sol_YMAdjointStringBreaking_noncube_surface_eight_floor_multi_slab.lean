-- Prove2me | solution 1 for YMAdjointStringBreaking.noncube_surface_eight_floor_multi_slab
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:27:55.844771+00:00
-- url     : https://prove2.me/submissions/6706f180-c82c-4aba-b956-21dbc17c1e3f

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem solution (s1 s2 : Nat)
    (h1 : 4 <= s1) (h2 : 4 <= s2) : 8 <= s1 + s2 := by
  exact Nat.add_le_add h1 h2
