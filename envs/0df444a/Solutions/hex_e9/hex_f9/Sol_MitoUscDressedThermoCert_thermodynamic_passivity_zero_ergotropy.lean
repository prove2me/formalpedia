-- Prove2me | solution 1 for MitoUscDressedThermoCert.thermodynamic_passivity_zero_ergotropy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:37:29.12119+00:00
-- url     : https://prove2.me/submissions/1dae3155-811f-4c7a-85fa-fcb1368a36b5

theorem solution (E0 E1 E2 p0 p1 p2 : Int)
    (hE01 : E0 <= E1) (hE12 : E1 <= E2) (hp1 : 0 <= p1) (hp2 : 0 <= p2) :
    E0 * (p0 + p1 + p2) <= E0 * p0 + E1 * p1 + E2 * p2 := by
  have h1 : E0 * p1 <= E1 * p1 := Int.mul_le_mul_of_nonneg_right hE01 hp1
  have h2 : E0 * p2 <= E2 * p2 := Int.mul_le_mul_of_nonneg_right (by omega) hp2
  rw [Int.mul_add, Int.mul_add]
  omega
