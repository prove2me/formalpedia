-- Prove2me | solution 1 for BrauerEPRMatching.k3_even_frustration_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:00:35.243149+00:00
-- url     : https://prove2.me/submissions/e37ba748-ed74-4ea7-85d0-5e6afd82aa3f

theorem solution (d : Int) (hd : 2 ≤ d) :
    d + 1 < d + 2 ∧ 0 < d :=
  ⟨by omega, by omega⟩
