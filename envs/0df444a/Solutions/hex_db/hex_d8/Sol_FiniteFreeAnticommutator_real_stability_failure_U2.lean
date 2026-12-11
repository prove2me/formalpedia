-- Prove2me | solution 1 for FiniteFreeAnticommutator.real_stability_failure_U2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:39:09.283174+00:00
-- url     : https://prove2.me/submissions/f66e7fef-35ea-4cd3-9318-10e01f7b97de

theorem solution :
    let im_w1 : Int := 35
    let im_w2 : Int := 11
    let im_x  : Int := 2
    im_w1 > 0 ∧ im_w2 > 0 ∧ im_x > 0 ∧
    6 * (-(im_x * im_x)) + 6 * (-(im_w1 + im_w2) * im_x) - (-(im_w1 - im_w2) * (im_w1 - im_w2)) = 0 := by
  decide
