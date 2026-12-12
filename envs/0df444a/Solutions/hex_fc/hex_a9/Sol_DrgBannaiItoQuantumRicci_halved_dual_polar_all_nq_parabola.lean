-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.halved_dual_polar_all_nq_parabola
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:25:48.658647+00:00
-- url     : https://prove2.me/submissions/b826baf6-5aed-4a6f-88d7-7f92267e4803

import Mathlib
set_option maxHeartbeats 4000000
theorem solution (q X : Int) (hq : q ≥ 2) (hX : X ≥ q * q) :
    let k_num := q * ((q * q * X - 1) * (q * X - 1))
    let a1_num := q * q * (q + 1) * X - q * q * q - 2 * q + 1
    let c2 := (q * q + 1) * (q * q + q + 1)
    (2 * c2 - 4) * k_num > (q + 1) * (a1_num * a1_num) := by
  intro k_num a1_num c2
  obtain ⟨d, hd⟩ : ∃ d, X = q * q + d ∧ 0 ≤ d := ⟨X - q*q, by ring, by linarith⟩
  obtain ⟨p, hp⟩ : ∃ p, q = 2 + p ∧ 0 ≤ p := ⟨q-2, by ring, by linarith⟩
  simp only [k_num, a1_num, c2]
  rw [hd.1, hp.1]
  have h1 := hd.2; have h2 := hp.2
  rw [gt_iff_lt, ← sub_pos]
  ring_nf
  lift p to ℕ using h2
  lift d to ℕ using h1
  positivity
