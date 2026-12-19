-- Prove2me | solution 1 for TrulySubquadratic3SUM.spinoti_he_bound_1818989613926173611
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:13:15.044905+00:00
-- url     : https://prove2.me/submissions/294b2282-89a4-4d3e-8eed-ef8551c8751c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification
import Theorems.hex_20.hex_31.Thm_TrulySubquadratic3SUM_row_bias_245ppm

private theorem weakenTime (Q : EndStatement.Problem) (r s : Rat)
    (h : r.num.toNat * s.den ≤ s.num.toNat * r.den)
    (sol : Q.SolvedInTime r) : Q.SolvedInTime s := by
  intro κ
  obtain ⟨P,b,T,⟨K,hK⟩,ok⟩ := sol κ
  refine ⟨P,b,T,⟨K ^ s.den,?_⟩,ok⟩
  intro n hn
  have pos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  have bound : (T n ^ s.den) ^ r.den ≤ (K ^ s.den * n ^ s.num.toNat) ^ r.den := by
    rw [← Nat.pow_mul, Nat.mul_comm s.den, Nat.pow_mul, Nat.mul_pow]
    refine Nat.le_trans (Nat.pow_le_pow_left (hK n hn) s.den) ?_
    rw [Nat.mul_pow, ← Nat.pow_mul n, ← Nat.pow_mul n]
    exact Nat.mul_le_mul (Nat.le_self_pow r.den_nz _) (Nat.pow_le_pow_right pos h)
  exact Nat.le_of_not_gt fun hgt => Nat.not_lt_of_ge bound (Nat.pow_lt_pow_left hgt r.den_nz)

theorem solution : EndStatement.ThreeSum.SolvedInTime 1.818989613926173611 := by
  exact weakenTime _ ((90949480617 : Rat) / 50000000000) _ (by decide +kernel) TrulySubquadratic3SUM.row_bias_245ppm

