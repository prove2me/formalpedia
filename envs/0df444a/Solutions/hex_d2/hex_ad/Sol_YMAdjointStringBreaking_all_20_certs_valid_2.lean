-- Prove2me | solution 2 for YMAdjointStringBreaking.all_20_certs_valid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:30:16.309581+00:00
-- url     : https://prove2.me/submissions/9dfd952f-5546-49cb-b1b0-6309908326a8

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem solution : allCerts.all certValid = true := by
  decide
