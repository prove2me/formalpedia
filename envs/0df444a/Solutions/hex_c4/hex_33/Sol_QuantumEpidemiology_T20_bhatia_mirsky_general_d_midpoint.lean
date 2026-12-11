-- Prove2me | solution 1 for QuantumEpidemiology.T20_bhatia_mirsky_general_d_midpoint
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:25:32.804897+00:00
-- url     : https://prove2.me/submissions/227777b3-24c7-43bc-aa91-b1afe22ae4b6

import Theorems.hex_62.hex_aa.Thm_QuantumEpidemiology_diff_sq
import Theorems.hex_36.hex_a6.Thm_QuantumEpidemiology_mul_const_prod
import Theorems.hex_72.hex_12.Thm_QuantumEpidemiology_mul_nonneg_int

open QuantumEpidemiology

theorem solution (x umin umax : Int)
    (hlo : umin ≤ x) (hhi : x ≤ umax) :
    (2 * x - (umax + umin)) * (2 * x - (umax + umin)) ≤ (umax - umin) * (umax - umin) := by
  have hfac : (umax - umin) * (umax - umin) - (2 * x - (umax + umin)) * (2 * x - (umax + umin)) =
      4 * (x - umin) * (umax - x) := by
    rw [diff_sq (umax - umin) (2 * x - (umax + umin))]
    have s1 : (umax - umin) - (2 * x - (umax + umin)) = 2 * (umax - x) := by omega
    have s2 : (umax - umin) + (2 * x - (umax + umin)) = 2 * (x - umin) := by omega
    rw [s1, s2, mul_const_prod 2 2 (umax - x) (x - umin), Int.mul_comm (umax - x) (x - umin), ← Int.mul_assoc]
    rfl
  have hnn : 0 ≤ 4 * (x - umin) * (umax - x) :=
    mul_nonneg_int (mul_nonneg_int (by omega) (by omega)) (by omega)
  omega
