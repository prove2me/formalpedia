-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.ag_snf_factor_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:29:14.994858+00:00
-- url     : https://prove2.me/submissions/960accea-0de7-4ef8-b8bb-0d05ec4a4ec6

theorem solution (q : Int) :
    (q * q + q) + 1 + (q * q - q - 2) + q + 1 = 2 * (q * q) + q := by
  omega
