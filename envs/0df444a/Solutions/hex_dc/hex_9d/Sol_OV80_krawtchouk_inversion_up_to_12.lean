-- Prove2me | solution 1 for OV80.krawtchouk_inversion_up_to_12
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:16:36.969881+00:00
-- url     : https://prove2.me/submissions/9ed75cde-72bf-4f4e-8481-489b230a90c6

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem solution : checkKrawtchoukInversionRange 12 = true := by
  decide
