-- Prove2me | solution 1 for QuantumMolecularMotors.T12_zero_dephasing_bunching_threshold_sqrt3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:15:30.683184+00:00
-- url     : https://prove2.me/submissions/c2b974dd-b433-4462-a984-066274068463

theorem solution (d : Int) :
    (1 * 1) * (1 + 2) + (1 - 2) * (d * d) = 3 - d * d := by
  omega
