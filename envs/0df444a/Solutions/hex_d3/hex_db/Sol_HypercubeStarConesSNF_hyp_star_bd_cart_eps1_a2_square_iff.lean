-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_bd_cart_eps1_a2_square_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:21:30.022184+00:00
-- url     : https://prove2.me/submissions/773658dc-cc68-44bc-96d0-e214c159bfea

theorem solution (d m : Int) :
    ((2 : Int) - 1) * ((d + 2) * (d + 2) - m) - ((2 : Int) - 2) * 0 = 0 ↔ m = (d + 2) * (d + 2) := by
  exact ⟨fun h => by omega, fun h => by omega⟩
