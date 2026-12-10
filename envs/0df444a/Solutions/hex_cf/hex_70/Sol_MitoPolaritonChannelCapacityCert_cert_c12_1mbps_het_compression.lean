-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.cert_c12_1mbps_het_compression
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:15:19.264006+00:00
-- url     : https://prove2.me/submissions/38798a9d-9bdb-4c50-add3-d216bfc4b761

import Mathlib.Tactic.NormNum

theorem solution :
    306 * 32610 < 100 * 100000 /\
    100 * 100000 < 307 * 32609 /\
    307 < 400 := by
  norm_num
