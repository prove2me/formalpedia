-- Prove2me | solution 2 for TrulySubquadratic3SUM.spinoti_he_bound_1818989613926173611
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:55:48.019285+00:00
-- url     : https://prove2.me/submissions/fbb04746-04ff-443a-b406-4aa5bafad6f4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ce.hex_9e.Thm_TrulySubquadratic3SUM_spinoti_he_exact
open EndStatement

private theorem relaxTime {Q : Problem} {r s : Rat}
    (h : Q.SolvedInTime r)
    (cross : r.num.toNat * s.den ≤ s.num.toNat * r.den) :
    Q.SolvedInTime s := by
  intro κ
  obtain ⟨P, b, T, ⟨K, hK⟩, correct⟩ := h κ
  refine ⟨P, b, T, ⟨K ^ s.den, ?_⟩, correct⟩
  intro n hn
  have hd : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
  apply Nat.le_of_not_gt
  intro bad
  apply Nat.not_le_of_lt (Nat.pow_lt_pow_left bad (Nat.ne_of_gt hd))
  calc
    (T n ^ s.den) ^ r.den = (T n ^ r.den) ^ s.den := by
      rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    _ ≤ (K * n ^ r.num.toNat) ^ s.den := Nat.pow_le_pow_left (hK n hn) _
    _ = K ^ s.den * n ^ (r.num.toNat * s.den) := by
      rw [Nat.mul_pow, Nat.pow_mul]
    _ ≤ (K ^ s.den) ^ r.den * n ^ (s.num.toNat * r.den) :=
      Nat.mul_le_mul (Nat.le_self_pow (Nat.ne_of_gt hd) _) (Nat.pow_le_pow_right (by omega) cross)
    _ = (K ^ s.den * n ^ s.num.toNat) ^ r.den := by
      rw [Nat.mul_pow, Nat.pow_mul]

theorem solution : ThreeSum.SolvedInTime
    1.818989613926173611 := by
  exact relaxTime TrulySubquadratic3SUM.spinoti_he_exact (by decide +kernel)

