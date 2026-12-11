-- Prove2me | solution 1 for QuantumEcology.T10_psd_sandwich_trace_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:15:33.628554+00:00
-- url     : https://prove2.me/submissions/0d2f9f77-b121-4b93-aeca-4e5975bca236

import Theorems.hex_53.hex_8c.Thm_QuantumEcology_sq_nonneg
import Theorems.hex_0d.hex_c2.Thm_QuantumEcology_two_mul_eq

open QuantumEcology

theorem solution (a1 a2 a3 y1 y2 y3 : Int)
    (hdet : a1 * a3 - a2 * a2 ≥ 0) :
    let tr_YAY := a1 * (y1 * y1 + y2 * y2) + 2 * a2 * (y1 * y2 + y2 * y3) + a3 * (y2 * y2 + y3 * y3)
    a1 * tr_YAY
    = (a1 * y1 + a2 * y2) * (a1 * y1 + a2 * y2)
    + (a1 * y2 + a2 * y3) * (a1 * y2 + a2 * y3)
    + (a1 * a3 - a2 * a2) * (y2 * y2 + y3 * y3) ∧
    a1 * tr_YAY ≥ 0 := by
  intro tr_YAY
  have hid : a1 * tr_YAY
      = (a1 * y1 + a2 * y2) * (a1 * y1 + a2 * y2)
      + (a1 * y2 + a2 * y3) * (a1 * y2 + a2 * y3)
      + (a1 * a3 - a2 * a2) * (y2 * y2 + y3 * y3) := by
    dsimp only [tr_YAY]
    simp only [two_mul_eq, Int.add_mul, Int.mul_add, Int.sub_mul]
    simp only [Int.mul_left_comm, Int.mul_comm]
    omega
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1 : (a1 * y1 + a2 * y2) * (a1 * y1 + a2 * y2) ≥ 0 := sq_nonneg _
  have h2 : (a1 * y2 + a2 * y3) * (a1 * y2 + a2 * y3) ≥ 0 := sq_nonneg _
  have h3 : y2 * y2 + y3 * y3 ≥ 0 := by
    have := sq_nonneg y2
    have := sq_nonneg y3
    omega
  have h4 : (a1 * a3 - a2 * a2) * (y2 * y2 + y3 * y3) ≥ 0 := Int.mul_nonneg hdet h3
  omega
