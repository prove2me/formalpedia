-- Prove2me | solution 1 for QuantumCloningEstimation.pc_1to2_d2_circle_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:16:46.716429+00:00
-- url     : https://prove2.me/submissions/f0c754f2-03d6-4e51-acb8-c61b86f923fc

theorem solution (lam w1 w2 : Int) :
    let d : Int := 2
    lam * (lam - w1 * (d - 2)) * (lam - w2 * (d - 2))
      - w1 * w1 * (d - 1) * (lam - w2 * (d - 2))
      - w2 * w2 * (d - 1) * (lam - w1 * (d - 2))
    = lam * (lam * lam - (w1 * w1 + w2 * w2)) := by
  dsimp only
  grind
