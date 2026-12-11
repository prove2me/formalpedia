-- Prove2me | solution 2 for QuantumImmunology.sos_mimicry_aux
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:59:46.336415+00:00
-- url     : https://prove2.me/submissions/5af18969-9eec-48b8-80e8-d30a9c1cd3e4

import Theorems.hex_2f.hex_62.Thm_QuantumImmunology_sq_sub_eq

open QuantumImmunology

theorem solution (D t : Int) :
    (D - t) * (D - t) - D * (D - 2 * t) = t * t := by
  rw [sq_sub_eq, Int.mul_sub]
  have hc : D * (2 * t) = 2 * (D * t) := by
    rw [← Int.mul_assoc, Int.mul_comm D 2, Int.mul_assoc]
  rw [hc]
  omega
