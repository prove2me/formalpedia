-- Prove2me | solution 2 for OAI.Laughlin.Certificate.yRow_5_5_3_4
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-28T21:06:19.13431+00:00
-- url     : https://prove2.me/submissions/8385082d-fd35-4195-8cde-14520d19d022

import Mathlib
import Definitions.hex_fc.hex_4f.Def_OAIQ047L000

open OAI.Laughlin.Certificate in
theorem solution : yRow 5 5 3 (rows[4]!) = (1122516649266680657945 / 939524096 : ℚ) := by
  decide +kernel
