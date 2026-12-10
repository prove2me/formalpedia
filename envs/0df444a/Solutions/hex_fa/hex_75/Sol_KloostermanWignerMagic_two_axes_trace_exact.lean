-- Prove2me | solution 1 for KloostermanWignerMagic.two_axes_trace_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:46:15.61914+00:00
-- url     : https://prove2.me/submissions/aa5cbd45-5390-4d35-b29d-258a57e16cfb

theorem solution (m : Int) :
    let d := 2 * m + 1
    (-2) + m * (1 - d) + (m - 1) * (-1 - d) = - (d - 1) * (d - 1) := by
  grind
