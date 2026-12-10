-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.distance_det_q4_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:32:12.050659+00:00
-- url     : https://prove2.me/submissions/dd6443bc-0fd1-4b63-af32-10e93cd5e80a

theorem solution :
    -(4 + 1 : Int) * (5 * 64 - 16 * 16 + 20 * 4 - 8) * (2 ^ 34) * ((-1 : Int) ^ 15) * ((4 - 2 : Int) ^ 19)
    = 6124895493223874560 := by decide
