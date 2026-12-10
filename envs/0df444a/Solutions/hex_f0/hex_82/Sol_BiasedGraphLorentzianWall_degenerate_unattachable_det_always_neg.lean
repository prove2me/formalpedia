-- Prove2me | solution 1 for BiasedGraphLorentzianWall.degenerate_unattachable_det_always_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:00:24.597102+00:00
-- url     : https://prove2.me/submissions/324439fa-96e1-45af-91cc-21f7af14aff7

theorem solution (r : Int) (hr : r ≥ 1) :
    0 - r < 0 := by
  omega
