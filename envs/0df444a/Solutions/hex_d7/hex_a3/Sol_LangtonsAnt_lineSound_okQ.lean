-- Prove2me | solution 1 for LangtonsAnt.lineSound_okQ
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:58.41828+00:00
-- url     : https://prove2.me/submissions/46d09a3c-4e15-4ce3-bf20-69937fb05f5c

import Definitions.hex_a6.hex_b4.Def_LangtonsAnt_FastLines
import Theorems.hex_99.hex_3f.Thm_LangtonsAnt_Line_soundQ

open LangtonsAnt in
theorem solution : LineSound Line.okQ := fun _ h ν => Line.soundQ h ν
