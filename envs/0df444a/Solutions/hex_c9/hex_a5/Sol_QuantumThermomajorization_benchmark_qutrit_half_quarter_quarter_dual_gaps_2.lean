-- Prove2me | solution 2 for QuantumThermomajorization.benchmark_qutrit_half_quarter_quarter_dual_gaps
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:32:22.816886+00:00
-- url     : https://prove2.me/submissions/2c21a628-294a-4606-af20-78a3c3419d34

theorem solution :
    -- g = (2/4, 1/4, 1/4): ETO gap 2*(1/4)*(1/4)/(1/2)^2 = 1/2:
    (2 * 1 * 1 * 2 = 1 * 2 * 2) ∧
    -- M = 1/2 >= A(1/2, 1/4) = 3/8: 4 >= 3
    (3 ≤ 4) ∧
    -- (sqrt(g_1*g_2)/(2*g_1))^2 = (1/8) / 1 = 1/8; (sqrt(g_2*g_3)/(2*g_1))^2 = 1/16:
    (1 * 16 = 2 * 8) := by
  omega
