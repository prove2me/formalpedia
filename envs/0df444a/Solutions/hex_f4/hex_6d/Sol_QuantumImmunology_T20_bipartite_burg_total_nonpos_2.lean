-- Prove2me | solution 2 for QuantumImmunology.T20_bipartite_burg_total_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:56:29.984202+00:00
-- url     : https://prove2.me/submissions/afd12b6c-a537-4d71-ae42-ce11468c0a96

theorem solution (b_mu a_mu d_r d_s d_gr d_gs : Int)
    (hbm : 0 < b_mu) (ham : 0 < a_mu)
    (hr : 0 ≤ d_r) (hs : 0 ≤ d_s) (hgr : 0 ≤ d_gr) (hgs : 0 ≤ d_gs) :
    -(b_mu * d_r) - (a_mu * d_s) - d_gr - d_gs ≤ 0 := by
  have p1 : 0 ≤ b_mu * d_r := Int.mul_nonneg (by omega) hr
  have p2 : 0 ≤ a_mu * d_s := Int.mul_nonneg (by omega) hs
  omega
