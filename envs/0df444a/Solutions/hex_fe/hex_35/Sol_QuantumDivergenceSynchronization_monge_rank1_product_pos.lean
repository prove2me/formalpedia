-- Prove2me | solution 1 for QuantumDivergenceSynchronization.monge_rank1_product_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:41:45.173181+00:00
-- url     : https://prove2.me/submissions/6516c8a8-5b92-4d57-bddd-f58d98c58480

import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos

open QuantumDivergenceSynchronization

theorem solution (xi xj yr ys : Int) (hx : xj < xi) (hy : ys < yr) :
    xi * yr - xi * ys - xj * yr + xj * ys = (xi - xj) * (yr - ys) ∧
    0 < xi * yr - xi * ys - xj * yr + xj * ys := by
  have hid : xi * yr - xi * ys - xj * yr + xj * ys = (xi - xj) * (yr - ys) := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  rw [hid]
  exact ⟨rfl, mul_pos_of_pos (xi - xj) (yr - ys) (by omega) (by omega)⟩
