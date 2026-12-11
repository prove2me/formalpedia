-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.cert_pentagon_beats_four_fifths
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:55:40.310803+00:00
-- url     : https://prove2.me/submissions/905924b8-717d-4ad6-9b00-494bcc46a3f1

theorem solution :
    (20 > 16) ∧ ((894425 : Nat) ^ 2 * 5 < 4 * 1000000 ^ 2 ∧ 4 * 1000000 ^ 2 < (894435 : Nat) ^ 2 * 5) := by
  decide
