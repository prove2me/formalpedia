-- Prove2me | solution 2 for MitoPolaritonChannelCapacityCert.cert_c12_1mbps_het_compression
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:15:59.887243+00:00
-- url     : https://prove2.me/submissions/0ea82a55-3470-4f36-bb1b-4486054b5be5

theorem solution :
    306 * 32610 < 100 * 100000 /\
    100 * 100000 < 307 * 32609 /\
    307 < 400 := by
  decide
