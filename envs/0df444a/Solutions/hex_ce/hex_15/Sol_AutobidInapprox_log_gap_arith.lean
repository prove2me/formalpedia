-- Prove2me | solution 1 for AutobidInapprox.log_gap_arith
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:59:54.87393+00:00
-- url     : https://prove2.me/submissions/7d34c4d1-ea2d-4ece-960f-22dd335fff5e

import Mathlib

theorem solution (δ C E s n k : ℝ) (hδ : 0 < δ) (hC : 0 < C) (hE : 0 < E) (hs : 0 < s)
    (hn : 0 < n) (hk : 0 < k) (hnb : n ≤ C * E * s) (hkb : k ≤ C * E * s)
    (hsig : s ≤ Real.exp (1 / δ)) :
    Real.log (n * k) ≤ 2 * Real.log (C * E) + 2 / δ ∧
      (Real.log (n * k) - 2 * Real.log (C * E)) / 6 ≤ 1 / (3 * δ) := by
  have hCE : 0 < C * E := mul_pos hC hE
  have hlogs : Real.log s ≤ 1 / δ := by
    rw [← Real.log_exp (1 / δ)]; exact Real.log_le_log hs hsig
  have hln : Real.log n ≤ Real.log (C * E) + Real.log s := by
    rw [← Real.log_mul hCE.ne' hs.ne']; exact Real.log_le_log hn hnb
  have hlk : Real.log k ≤ Real.log (C * E) + Real.log s := by
    rw [← Real.log_mul hCE.ne' hs.ne']; exact Real.log_le_log hk hkb
  have h1 : Real.log (n * k) ≤ 2 * Real.log (C * E) + 2 / δ := by
    rw [Real.log_mul hn.ne' hk.ne']
    have : 2 / δ = 2 * (1 / δ) := by ring
    linarith
  refine ⟨h1, ?_⟩
  have : 1 / (3 * δ) = (2 / δ) / 6 := by field_simp; ring
  rw [this]
  linarith
