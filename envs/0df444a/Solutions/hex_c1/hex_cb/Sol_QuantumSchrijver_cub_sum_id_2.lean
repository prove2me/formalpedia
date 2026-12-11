-- Prove2me | solution 2 for QuantumSchrijver.cub_sum_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:42:18.87082+00:00
-- url     : https://prove2.me/submissions/0bb9f893-6a12-45b4-ace1-2dc06fcc9a51

theorem solution (a b c : Int) :
    (a + b + c) * (a + b + c) * (a + b + c) =
      a * (a * a) + b * (b * b) + c * (c * c) +
      3 * (a + b + c) * (a * b + b * c + c * a) - 3 * (a * (b * c)) := by
  have c_ba : b * a = a * b := Int.mul_comm b a
  have c_ca : c * a = a * c := Int.mul_comm c a
  have c_cb : c * b = b * c := Int.mul_comm c b
  have h2 : b * (a * b) = a * (b * b) := by rw [Int.mul_comm b (a * b), Int.mul_assoc]
  have h3 : b * (a * c) = a * (b * c) := by rw [Int.mul_comm b (a * c), Int.mul_assoc, c_cb]
  have h5 : c * (a * b) = a * (b * c) := by rw [Int.mul_comm c (a * b), Int.mul_assoc]
  have h6 : c * (a * c) = a * (c * c) := by rw [Int.mul_comm c (a * c), Int.mul_assoc]
  have h8 : c * (b * c) = b * (c * c) := by rw [Int.mul_comm c (b * c), Int.mul_assoc]
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, c_ba, c_ca, c_cb, h2, h3, h5, h6, h8]
  omega
