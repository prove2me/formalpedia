-- Prove2me | solution 1 for QuantumCloningEstimation.free_anticlone_slater_box_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:13:29.791093+00:00
-- url     : https://prove2.me/submissions/65152a5e-4808-404a-a8e8-5a794fea4d3f

theorem solution (d K : Int) :
    (K - 1) + (d - 1) * (K - 1) = d * (K - 1) := by
  grind
