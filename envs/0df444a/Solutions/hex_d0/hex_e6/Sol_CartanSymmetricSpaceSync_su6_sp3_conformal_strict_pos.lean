-- Prove2me | solution 1 for CartanSymmetricSpaceSync.su6_sp3_conformal_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:41:47.973472+00:00
-- url     : https://prove2.me/submissions/fd95d71f-5059-4d7e-a299-5fc9948445a8

theorem solution
    (u x y z : Int) (hu : 0 < u)
    (hx0 : 0 ≤ x) (hxu : x ≤ u)
    (hy0 : 0 ≤ y) (hyu : y ≤ u)
    (hz0 : 0 ≤ z) (hzu : z ≤ u)
    (hpos : 0 < x + y + z) :
    0 < 48 * (u * u) * (x + y + z) - 40 * u * ((x + y + z) * (x + y + z)) +
        240 * u * (x * y + y * z + z * x) - 288 * (x * y * z) := by
  have hsq : (x + y + z) * (x + y + z) = x * x + y * y + z * z + 2 * (x * y + y * z + z * x) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have hxy : y * x = x * y := Int.mul_comm y x
    have hxz : x * z = z * x := Int.mul_comm x z
    have hyz : z * y = y * z := Int.mul_comm z y
    omega
  have hx1 : 0 ≤ x * (u - x) := Int.mul_nonneg hx0 (by omega)
  have hy1 : 0 ≤ y * (u - y) := Int.mul_nonneg hy0 (by omega)
  have hz1 : 0 ≤ z * (u - z) := Int.mul_nonneg hz0 (by omega)
  have hxx : x * x ≤ u * x := by
    have : x * (u - x) = u * x - x * x := by rw [Int.mul_sub, Int.mul_comm x u]
    omega
  have hyy : y * y ≤ u * y := by
    have : y * (u - y) = u * y - y * y := by rw [Int.mul_sub, Int.mul_comm y u]
    omega
  have hzz : z * z ≤ u * z := by
    have : z * (u - z) = u * z - z * z := by rw [Int.mul_sub, Int.mul_comm z u]
    omega
  have hxy0 : 0 ≤ x * y := Int.mul_nonneg hx0 hy0
  have hyz0 : 0 ≤ y * z := Int.mul_nonneg hy0 hz0
  have hzx0 : 0 ≤ z * x := Int.mul_nonneg hz0 hx0
  have hxyz1 : x * y * z ≤ u * (x * y) := by
    have h0 : 0 ≤ (x * y) * (u - z) := Int.mul_nonneg hxy0 (by omega)
    have heq : (x * y) * (u - z) = u * (x * y) - x * y * z := by
      rw [Int.mul_sub, Int.mul_comm (x * y) u]
    omega
  have hxyz2 : x * y * z ≤ u * (y * z) := by
    have h0 : 0 ≤ (y * z) * (u - x) := Int.mul_nonneg hyz0 (by omega)
    have heq : (y * z) * (u - x) = u * (y * z) - x * y * z := by
      rw [Int.mul_sub, Int.mul_comm (y * z) u]
      have hperm : y * z * x = x * y * z := by
        rw [Int.mul_comm (y * z) x, Int.mul_assoc]
      omega
    omega
  have hxyz3 : x * y * z ≤ u * (z * x) := by
    have h0 : 0 ≤ (z * x) * (u - y) := Int.mul_nonneg hzx0 (by omega)
    have heq : (z * x) * (u - y) = u * (z * x) - x * y * z := by
      rw [Int.mul_sub, Int.mul_comm (z * x) u]
      have hperm : z * x * y = x * y * z := by
        rw [Int.mul_assoc, Int.mul_comm z (x * y)]
      omega
    omega
  have h3e3 : 3 * (x * y * z) ≤ u * (x * y + y * z + z * x) := by
    rw [Int.mul_add, Int.mul_add]
    omega
  have hsum_sq : x * x + y * y + z * z ≤ u * (x + y + z) := by
    rw [Int.mul_add, Int.mul_add]
    omega
  have hterm1 : 40 * u * (x * x + y * y + z * z) ≤ 40 * (u * u) * (x + y + z) := by
    have h40u : 0 ≤ 40 * u := by omega
    have hle := Int.mul_le_mul_of_nonneg_left hsum_sq h40u
    have hrew : 40 * u * (u * (x + y + z)) = 40 * (u * u) * (x + y + z) := by
      rw [← Int.mul_assoc (40 * u) u (x + y + z), Int.mul_assoc 40 u u]
    omega
  have hsq_exp : 40 * u * ((x + y + z) * (x + y + z)) =
                 40 * u * (x * x + y * y + z * z) + 80 * u * (x * y + y * z + z * x) := by
    rw [hsq, Int.mul_add]
    have h80 : 40 * u * (2 * (x * y + y * z + z * x)) = 80 * u * (x * y + y * z + z * x) := by
      rw [← Int.mul_assoc (40 * u) 2 (x * y + y * z + z * x)]
      have : 40 * u * 2 = 80 * u := by omega
      rw [this]
    omega
  have hpos_e1 : 0 < 8 * (u * u) * (x + y + z) :=
    Int.mul_pos (Int.mul_pos (by decide) (Int.mul_pos hu hu)) hpos
  have hpos_e2 : 0 ≤ 64 * u * (x * y + y * z + z * x) :=
    Int.mul_nonneg (by omega) (by omega)
  have h288 : 288 * (x * y * z) ≤ 96 * u * (x * y + y * z + z * x) := by
    have h96 := Int.mul_le_mul_of_nonneg_left h3e3 (by decide : (0 : Int) ≤ 96)
    have hL : 96 * (3 * (x * y * z)) = 288 * (x * y * z) := by
      rw [← Int.mul_assoc]; rfl
    have hR : 96 * (u * (x * y + y * z + z * x)) = 96 * u * (x * y + y * z + z * x) := by
      rw [← Int.mul_assoc]
    omega
  have hsplit : 240 * u * (x * y + y * z + z * x) =
                80 * u * (x * y + y * z + z * x) +
                96 * u * (x * y + y * z + z * x) +
                64 * u * (x * y + y * z + z * x) := by
    have : 240 * u = 80 * u + 96 * u + 64 * u := by omega
    rw [this, Int.add_mul, Int.add_mul]
  have h48split : 48 * (u * u) * (x + y + z) =
                  40 * (u * u) * (x + y + z) + 8 * (u * u) * (x + y + z) := by
    have : 48 * (u * u) = 40 * (u * u) + 8 * (u * u) := by omega
    rw [this, Int.add_mul]
  omega
