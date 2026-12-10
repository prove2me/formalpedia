-- Prove2me | solution 1 for BiasedGraphLorentzianWall.character_orthogonality_average_eq_wall
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:01:26.637331+00:00
-- url     : https://prove2.me/submissions/af28a83e-849f-4e63-8c2a-e3d89e79baa6

theorem solution (m S : Int) (horth : 1 + S = 0) :
    2 * (m - 1) - 2 * S = 2 * m := by
  omega
