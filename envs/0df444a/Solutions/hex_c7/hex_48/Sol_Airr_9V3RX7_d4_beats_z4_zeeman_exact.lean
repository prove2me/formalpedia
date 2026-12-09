-- Prove2me | solution 1 for Airr_9V3RX7.d4_beats_z4_zeeman_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:21:15.94923+00:00
-- url     : https://prove2.me/submissions/be491a42-31d3-425e-af1d-a619ff95409e

theorem solution :
    -- sqrt(3) < 1 + sqrt(2)  <=>  3 < 3 + 2*sqrt(2) (trivial!) and (sqrt(3))^2 = 3 < (1 + 14/10)^2 = 576/100
    (3 * 100 < 24 * 24) ∧
    -- 1.39 < (1 + sqrt(2))/sqrt(3): (139/100)*sqrt(3) < 1 + 1414/1000 <=> 139^2 * 3 * 100 < 2414^2
    (139 * 139 * 3 * 100 < 2414 * 2414) ∧
    -- 2*sqrt(3) < 3*(1 + sqrt(2)): (2*sqrt(3))^2 = 12 < (3 * 24/10)^2 = 5184/100
    (12 * 100 < 72 * 72) ∧
    -- 160 * sqrt(3) < 400 (even at n = 1, G_1 = 1!): 160^2 * 3 = 76800 < 160000 = 400^2
    (160 * 160 * 3 < 400 * 400) := by
  decide
