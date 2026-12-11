-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.mul_pos_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:54:11.024789+00:00
-- url     : https://prove2.me/submissions/b4c33182-480e-41d0-bcf4-e928d2f732fe

theorem solution {a b : Int} (ha : a > 0) (hb : b > 0) : a * b > 0 := by
  have h : (a - 1) * (b - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have heq : a * b = (a - 1) * (b - 1) + a + b - 1 := by grind
  omega
