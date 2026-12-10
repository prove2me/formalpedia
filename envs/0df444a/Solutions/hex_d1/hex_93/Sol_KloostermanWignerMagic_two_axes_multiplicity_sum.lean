-- Prove2me | solution 1 for KloostermanWignerMagic.two_axes_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:45:58.746407+00:00
-- url     : https://prove2.me/submissions/96ce217c-c52c-4d99-b710-536d67752250

theorem solution (m : Int) :
    1 + 1 + m + (m - 1) = 2 * m + 1 := by
  omega
