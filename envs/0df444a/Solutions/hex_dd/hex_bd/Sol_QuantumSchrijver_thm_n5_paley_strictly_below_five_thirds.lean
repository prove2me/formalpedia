-- Prove2me | solution 1 for QuantumSchrijver.thm_n5_paley_strictly_below_five_thirds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:47:10.143647+00:00
-- url     : https://prove2.me/submissions/a27b13b2-2c84-4740-89ce-4f328465091b

theorem solution :
    let pf : Int := 1 * 1 - 1 * 1 + (-1) * 1
    pf = -1 ∧
    (256 : Int) + 160 + 5 = 421 ∧
    (421 : Int) * 3 < 5 * 256 := by
  decide
