-- Prove2me | solution 1 for FrontierF132.odd_cycle_c5_core_elimination
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:58:41.295232+00:00
-- url     : https://prove2.me/submissions/0425c2f6-d6de-4aa7-9cdd-8ac4735786b7

theorem solution :
    let a00 : Int := 1
    let a01 : Int := -1
    let a10 : Int := 1
    let a11 : Int := 5
    let b00 := a00 + a01
    let b10 := a10 + a11
    b00 = 0 ∧ b10 = 6 ∧ (b10 = 2 * 3) := by
  decide
