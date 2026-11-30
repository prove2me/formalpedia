-- Prove2me | solution 1 for OAI.Laughlin.Certificate.yRow_7_5_3_2_s50
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-31T19:02:34.200582+00:00
-- url     : https://prove2.me/submissions/5ed8de6b-a0e0-4be7-b852-45be4874fc03

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Definitions.hex_e1.hex_e2.Def_OAIQ050L001

open OAI OAI.Laughlin.Certificate

theorem solution :
    yRow 7 5 3 (rows[2]!) = (-23803270741598517863565 / 33554432 : ℚ) := by
  decide +kernel
