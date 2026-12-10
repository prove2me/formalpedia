-- Prove2me | solution 1 for QuantumImmunology.T20_bipartite_burg_total_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:35:15.462239+00:00
-- url     : https://prove2.me/submissions/0a9a501d-e545-4f96-b8a1-e78593142ddd

import Mathlib.Tactic

theorem solution (b_mu a_mu d_r d_s d_gr d_gs : Int)
    (hbm : 0 < b_mu) (ham : 0 < a_mu)
    (hr : 0 ≤ d_r) (hs : 0 ≤ d_s) (hgr : 0 ≤ d_gr) (hgs : 0 ≤ d_gs) :
    -(b_mu * d_r) - (a_mu * d_s) - d_gr - d_gs ≤ 0 := by
  nlinarith [mul_nonneg hbm.le hr, mul_nonneg ham.le hs]
