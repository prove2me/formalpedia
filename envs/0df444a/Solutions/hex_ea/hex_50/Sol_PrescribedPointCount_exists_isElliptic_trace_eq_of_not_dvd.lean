-- Prove2me | solution 1 for PrescribedPointCount.exists_isElliptic_trace_eq_of_not_dvd
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T00:28:48.366398+00:00
-- url     : https://prove2.me/submissions/4bb787f3-6716-4fe8-b7df-0e1d02d3c3e5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_0d.hex_0b.Thm_PrescribedPointCount_exists_isElliptic_trace_eq_of_not_dvd_pos
import Theorems.hex_0c.hex_79.Thm_PrescribedPointCount_exists_isElliptic_trace_eq_of_not_dvd_neg
open PrescribedPointCount

theorem solution (p : ℕ) [Fact p.Prime] (t : ℤ)
    (ht : t ^ 2 ≤ 4 * (p : ℤ)) (hpt : ¬ (p : ℤ) ∣ t) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧
      (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = t := by
  have htne : t ≠ 0 := by
    intro h
    apply hpt
    rw [h]
    exact dvd_zero _
  by_cases hpos : 0 < t
  · exact exists_isElliptic_trace_eq_of_not_dvd_pos p t ht hpt hpos
  · have hneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hpos) htne
    exact exists_isElliptic_trace_eq_of_not_dvd_neg p t ht hpt hneg
