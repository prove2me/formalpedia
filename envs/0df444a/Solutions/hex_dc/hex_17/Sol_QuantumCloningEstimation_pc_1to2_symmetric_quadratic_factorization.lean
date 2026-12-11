-- Prove2me | solution 1 for QuantumCloningEstimation.pc_1to2_symmetric_quadratic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:16:35.08624+00:00
-- url     : https://prove2.me/submissions/4286bc5a-a9b8-4608-b2d2-f0363c40b57f

theorem solution (d lam w : Int) :
    lam * (lam - w * (d - 2)) * (lam - w * (d - 2))
      - w * w * (d - 1) * (lam - w * (d - 2))
      - w * w * (d - 1) * (lam - w * (d - 2))
    = (lam - w * (d - 2)) * (lam * lam - w * (d - 2) * lam - 2 * w * w * (d - 1)) := by
  grind
