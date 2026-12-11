-- Prove2me | solution 1 for QuantumCloningEstimation.brauer_b3_cubic_d2_circle_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:14:59.693068+00:00
-- url     : https://prove2.me/submissions/0de1f88a-207a-4155-8969-48bdabd107f8

theorem solution (lam w1 w2 : Int) :
    let d : Int := 2
    lam * lam * lam - (d + 1) * (w1 + w2) * lam * lam
      + ((d * d + 2 * d - 2) * w1 * w2 - (w1 * w1 + w2 * w2)) * lam
      + (w1 + w2) * ((d + 1) * (w1 * w1 + w2 * w2) - 2 * w1 * w2)
    = (lam - (w1 + w2)) * ((lam - (w1 + w2)) * (lam - (w1 + w2)) - 4 * (w1 * w1 + w2 * w2)) := by
  dsimp only
  grind
