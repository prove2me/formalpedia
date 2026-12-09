-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.BergDual.sqrt_le_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:20:18.158565+00:00
-- url     : https://prove2.me/submissions/98d2f75d-be4a-4ded-b147-383e8c3a6b20

import Mathlib
set_option autoImplicit false

theorem solution {t N A pn hh lf : ℝ} (hN : 0 < N) (h1 : t * N ≤ (A * pn) ^ 2)
    (h2 : A ^ 2 ≤ lf ^ 2 * N * hh ^ 2) (hlf : 0 < lf) (hpn : 0 < pn) (hh0 : 0 < hh) :
    Real.sqrt t ≤ lf * pn * hh := by
  rw [Real.sqrt_le_left (by positivity)]
  have : t * N ≤ (lf * pn * hh) ^ 2 * N := by
    calc t * N ≤ (A * pn) ^ 2 := h1
      _ = A ^ 2 * pn ^ 2 := by ring
      _ ≤ (lf ^ 2 * N * hh ^ 2) * pn ^ 2 := by gcongr
      _ = (lf * pn * hh) ^ 2 * N := by ring
  exact le_of_mul_le_mul_right this hN
