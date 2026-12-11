-- Prove2me | solution 1 for QuantumIonChannels.T03_energy_balance_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:14:57.083023+00:00
-- url     : https://prove2.me/submissions/14266a76-e91a-4c20-8261-523111735b12

theorem solution (A y V : Int) :
    (A - 1) * y * V + (-((A - 1) * y * V)) = 0 := by
  omega
