-- Prove2me | solution 1 for QuantumCRNT.T19_L3_zero_dephasing_25pct_boost
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:38:35.662139+00:00
-- url     : https://prove2.me/submissions/d86b27c6-7cc6-4839-9e8a-5ec63626d79e

theorem solution (k : Int) (hk : 0 < k) :
    4 * k < 5 * k := by omega
