-- Prove2me | solution 1 for ThooftVorticesCerts.table3_2d_exact_identities_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:41:47.823191+00:00
-- url     : https://prove2.me/submissions/0a939498-87a6-4d57-9220-f18e640f4eb8

import Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM

open ThooftVorticesCerts

theorem solution :
    (table3Rows.length == 6 && checkAllList checkExact2DRow table3Rows) = true := by decide +kernel
