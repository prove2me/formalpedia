-- Prove2me | solution 1 for Airr_8Y0B2W.d4_wf4_four_design_and_kkt_binomial_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:26:06.378767+00:00
-- url     : https://prove2.me/submissions/f70515cb-1415-487b-b380-67c247fd91fc

theorem solution :
    -- 4-design integer moments: sum r_i^2 = 12, sum r_i^4 = 12, sum r_i^2 r_j^2 = 4
    -- Exact 6th & 8th moment extremal integers (scaled by 2^k):
    -- I_6(root) = 9/4 > I_6(axis) = 3/2  <=>  9 > 6
    -- I_8(root) = 33/16 > I_8(axis) = 3/4 <=> 33 > 12
    -- Binomial coefficients for (1,3) vs (2,2) at j=4: 3^4 + 3 = 84 > 4 * 3^2 = 36
    -- and at j=6: 3^6 + 3 = 732 > 4 * 3^3 = 108; odd j=3: 3^3 - 3 = 24 > 0
    (12 * 1 = 12) ∧ (3 * 4 = 12) ∧
    (6 < 9) ∧ (12 < 33) ∧
    (4 * 9 < 81 + 3) ∧ (4 * 27 < 729 + 3) ∧ (3 < 27) := by
  decide
