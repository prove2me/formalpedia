-- Prove2me | solution 1 for Antidistinguishability.concave_quadratic_endpoint_min
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:51:47.999434+00:00
-- url     : https://prove2.me/submissions/3f335571-4bda-4f37-8873-67aec75bd79e

theorem solution (a b lo hi x min_v : Int)
    (hb : 0 ≤ b) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hA : min_v ≤ a * lo - b * (lo * lo))
    (hB : min_v ≤ a * hi - b * (hi * hi)) :
    min_v ≤ a * x - b * (x * x) := by
  if hzero : hi = lo then
    have hxeq : x = lo := by omega
    rw [hxeq]; exact hA
  else
    have d1 : 0 ≤ x - lo := by omega
    have d2 : 0 ≤ hi - x := by omega
    have hpos : 0 < hi - lo := by omega
    have w : 0 ≤ b * ((x - lo) * (hi - x)) := Int.mul_nonneg hb (Int.mul_nonneg d1 d2)
    have hcomb : (hi - lo) * (a * x - b * (x * x))
        = (hi - x) * (a * lo - b * (lo * lo)) + (x - lo) * (a * hi - b * (hi * hi))
          + (hi - lo) * (b * ((x - lo) * (hi - x))) := by
      have j1 : (x - lo) * (hi - x) = x * hi - x * x - lo * hi + lo * x := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have : lo * hi = lo * hi := rfl
        omega
      rw [j1]
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
      have k1 : hi * (a * x) = a * (hi * x) := by ac_rfl
      have k2 : lo * (a * x) = a * (lo * x) := by ac_rfl
      have k3 : hi * (a * lo) = a * (hi * lo) := by ac_rfl
      have k4 : x * (a * lo) = a * (lo * x) := by ac_rfl
      have k5 : x * (a * hi) = a * (hi * x) := by ac_rfl
      have k6 : lo * (a * hi) = a * (hi * lo) := by ac_rfl
      have l1 : hi * (b * (x * x)) = b * (hi * x * x) := by ac_rfl
      have l2 : lo * (b * (x * x)) = b * (lo * x * x) := by ac_rfl
      have l3 : hi * (b * (lo * lo)) = b * (hi * lo * lo) := by ac_rfl
      have l4 : x * (b * (lo * lo)) = b * (x * lo * lo) := by ac_rfl
      have l5 : x * (b * (hi * hi)) = b * (x * hi * hi) := by ac_rfl
      have l6 : lo * (b * (hi * hi)) = b * (lo * hi * hi) := by ac_rfl
      have m1 : hi * (b * (x * hi)) = b * (x * hi * hi) := by ac_rfl
      have m2 : hi * (b * (x * x)) = b * (hi * x * x) := by ac_rfl
      have m3 : hi * (b * (lo * hi)) = b * (lo * hi * hi) := by ac_rfl
      have m4 : hi * (b * (lo * x)) = b * (hi * lo * x) := by ac_rfl
      have m5 : lo * (b * (x * hi)) = b * (hi * lo * x) := by ac_rfl
      have m6 : lo * (b * (x * x)) = b * (lo * x * x) := by ac_rfl
      have m7 : lo * (b * (lo * hi)) = b * (hi * lo * lo) := by ac_rfl
      have m8 : lo * (b * (lo * x)) = b * (x * lo * lo) := by ac_rfl
      simp only [k1, k2, k3, k4, k5, k6, l1, l2, l3, l4, l5, l6, m1, m3, m4, m5, m7, m8]
      omega
    have m1 : (hi - x) * min_v ≤ (hi - x) * (a * lo - b * (lo * lo)) :=
      Int.mul_le_mul_of_nonneg_left hA d2
    have m2 : (x - lo) * min_v ≤ (x - lo) * (a * hi - b * (hi * hi)) :=
      Int.mul_le_mul_of_nonneg_left hB d1
    have mw : 0 ≤ (hi - lo) * (b * ((x - lo) * (hi - x))) :=
      Int.mul_nonneg (Int.le_of_lt hpos) w
    have hsum : (hi - lo) * min_v ≤ (hi - lo) * (a * x - b * (x * x)) := by
      have s1 : (hi - lo) * min_v = (hi - x) * min_v + (x - lo) * min_v := by
        simp only [Int.sub_mul]; omega
      rw [hcomb, s1]
      omega
    exact Int.le_of_mul_le_mul_left hsum hpos
