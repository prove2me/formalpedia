-- Prove2me | solution 1 for QuantumEcology.T35_viability_volume_constant_squared
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:19:58.321417+00:00
-- url     : https://prove2.me/submissions/c56c1d49-6da2-48f0-80ec-2fa8a11203ec

import Mathlib.Tactic

theorem solution : (48 : Int) * 48 * 27 = 256 * 243 := by norm_num
