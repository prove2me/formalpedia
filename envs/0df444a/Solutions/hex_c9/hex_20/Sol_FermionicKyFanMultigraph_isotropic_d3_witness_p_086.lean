-- Prove2me | solution 1 for FermionicKyFanMultigraph.isotropic_d3_witness_p_086
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:42:29.86458+00:00
-- url     : https://prove2.me/submissions/d493d96f-f88f-4930-8def-cb1e4c7aa943

import Mathlib.Tactic

theorem solution :
    (16 * 43 - 7 * 50) * (16 * 43 - 7 * 50) > 45 * (50 * 50) := by
  decide
