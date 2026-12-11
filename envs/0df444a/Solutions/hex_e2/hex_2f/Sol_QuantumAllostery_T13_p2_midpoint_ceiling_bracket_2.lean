-- Prove2me | solution 2 for QuantumAllostery.T13_p2_midpoint_ceiling_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:16:08.50692+00:00
-- url     : https://prove2.me/submissions/53e46173-67e0-4a58-a984-5813cbac8e31

theorem solution :
    (17320 * 17320 : Int) < 3 * 10000 * 10000 ∧
    (3 * 10000 * 10000 : Int) < (17321 * 17321 : Int) :=
  ⟨by omega, by omega⟩
