-- Prove2me | solution 1 for YMAdjointStringBreaking.all_20_certs_valid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:30:12.212614+00:00
-- url     : https://prove2.me/submissions/3dcc49dc-c005-41de-8fdf-8836e8fd7851

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem solution : allCerts.all certValid = true := by
  decide +kernel
