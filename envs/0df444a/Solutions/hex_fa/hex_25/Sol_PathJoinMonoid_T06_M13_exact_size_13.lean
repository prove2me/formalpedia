-- Prove2me | solution 1 for PathJoinMonoid.T06_M13_exact_size_13
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:29:39.642752+00:00
-- url     : https://prove2.me/submissions/844a3dac-7f37-41a1-98f3-793bfb4cbf38

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution : M13.length = 13 ∧ M13.Nodup := by
  decide
