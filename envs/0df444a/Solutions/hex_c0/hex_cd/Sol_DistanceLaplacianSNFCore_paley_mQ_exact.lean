-- Prove2me | solution 1 for DistanceLaplacianSNFCore.paley_mQ_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:54:08.055108+00:00
-- url     : https://prove2.me/submissions/daef51dd-d910-41a6-9552-5e62180839f4

theorem solution (t : Nat) (ht : 1 <= t) :
    4 * (36 * t * t - 19 * t + 2) + 37 * (4 * t + 1) =
      9 * (4 * t + 1) * (4 * t + 1) + 36 := by
  have h1 : 19 * t <= 36 * t * t := by
    have hmul : t <= t * t := by
      have := Nat.mul_le_mul_left t ht
      simpa using this
    have h36 : 36 * t <= 36 * (t * t) := Nat.mul_le_mul_left 36 hmul
    rw [← Nat.mul_assoc] at h36
    omega
  have hsq : (4 * t + 1) * (4 * t + 1) = 16 * (t * t) + 8 * t + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have h44 : 4 * t * (4 * t) = 16 * (t * t) := by
      calc 4 * t * (4 * t) = 4 * (t * (4 * t)) := Nat.mul_assoc 4 t (4 * t)
        _ = 4 * ((4 * t) * t) := by rw [Nat.mul_comm t (4 * t)]
        _ = 4 * (4 * (t * t)) := by rw [Nat.mul_assoc 4 t t]
        _ = 16 * (t * t) := by rw [← Nat.mul_assoc]
    omega
  have h9sq : 9 * (4 * t + 1) * (4 * t + 1) = 144 * (t * t) + 72 * t + 9 := by
    rw [Nat.mul_assoc, hsq, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
    omega
  have h36tt : 36 * t * t = 36 * (t * t) := Nat.mul_assoc 36 t t
  rw [h9sq, h36tt]
  omega
