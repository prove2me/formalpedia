-- Prove2me | solution 2 for QuantumAllostery.T29_N3_fully_bound_beats_classical_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:20:13.987314+00:00
-- url     : https://prove2.me/submissions/e2775a7a-9d7e-487f-b6c3-9e2113845161

theorem solution :
    -- -1/4 + 1/10 + 2/100 = (-25 + 10 + 2)/100 = -13/100 < 0!
    (-25 + 10 + 2 : Int) = -13 ∧ (0 : Int) < 13 :=
  ⟨by omega, by omega⟩
