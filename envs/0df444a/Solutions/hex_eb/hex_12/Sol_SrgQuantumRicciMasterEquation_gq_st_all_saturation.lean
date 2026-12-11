-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.gq_st_all_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:57:07.832339+00:00
-- url     : https://prove2.me/submissions/61502933-5015-4b1e-b18a-219cd969f0bb

import Mathlib
theorem solution (s t : Int) (hs : s ≥ 1) (ht : t ≥ 1) :
    let v := (s + 1) * (s * t + 1)
    let k := s * (t + 1)
    let lam := s - 1
    let mu := t + 1
    (2 * k * mu - 4 * k + 4 * mu) * v > 4 * mu ∧
    4 * ((-1) * (-1) - lam * (-1)) > 0 := by
  intro v k lam mu
  constructor
  · have hB : 2 * k * mu - 4 * k + 4 * mu = (t + 1) * (2 * s * (t - 1) + 4) := by
      simp only [k, mu]; ring
    have hst : 0 ≤ s * (t - 1) := mul_nonneg (by omega) (by omega)
    have hB4 : 4 ≤ 2 * s * (t - 1) + 4 := by nlinarith
    have hv : 4 ≤ v := by
      have : 1 ≤ s * t := by nlinarith
      simp only [v]; nlinarith
    have hmu : 0 < t + 1 := by omega
    rw [hB]
    have h5 : 16 ≤ (2 * s * (t - 1) + 4) * v := by nlinarith
    have : (t + 1) * 16 ≤ (t + 1) * ((2 * s * (t - 1) + 4) * v) := mul_le_mul_of_nonneg_left h5 hmu.le
    simp only [mu]; nlinarith
  · simp only [lam]; omega
