-- Prove2me | solution 1 for DistanceThreeEigSwitching.thm1_lattice_two_param_det_and_trace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T16:22:39.199374+00:00
-- url     : https://prove2.me/submissions/6cf5b266-93a4-41f7-85cd-b8bdb0eeaaec

import Mathlib.Tactic.Ring

theorem solution (t p : Int) :
    let h11 : Int := p * (2 * t - 1) - t
    let h22 : Int := (t - p) * (2 * t - 1) - t
    let q : Int := p * (t - p)
    let cNum : Int := 3 * (t - 2) * q - 4 * t * (t - 1)
    let cDen : Int := 3 * (t - 2) * q
    (h11 + h22 = t * (2 * t - 3)) ∧
    (4 * h11 * h22 * cDen -
      q * ((9 * t * t + (t - 2) * (t - 2)) * cDen + 6 * t * (t - 2) * cNum) = 0) := by
  intro h11 h22 q cNum cDen
  constructor
  · simp only [h11, h22]; ring
  · simp only [h11, h22, q, cNum, cDen]; ring
