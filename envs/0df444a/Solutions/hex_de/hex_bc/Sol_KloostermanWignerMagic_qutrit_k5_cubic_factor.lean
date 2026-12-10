-- Prove2me | solution 1 for KloostermanWignerMagic.qutrit_k5_cubic_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:45:30.614782+00:00
-- url     : https://prove2.me/submissions/bf607c1f-848d-4a03-acb2-b44249537ce2

theorem solution (lam : Int) :
    lam * lam * lam + 5 * lam * lam + 5 * lam - 2 = (lam + 2) * (lam * lam + 3 * lam - 1) := by
  grind
