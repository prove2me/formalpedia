-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.blowup2_psd_deletion_exact_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:07:08.209721+00:00
-- url     : https://prove2.me/submissions/cfc21e50-5fbc-4cc7-a112-9fcec2fa801b

theorem solution (q K' r : Int) :
    let N' := K' + r
    2 * (K' * (N' - 1) + q * K' - r * (q - 1)) - (N' * (N' - 1) + K' * (K' + 1)) =
      2 * K' * (q - 1) - 2 * r * (q - 1) - r * (r - 1) := by
  dsimp only
  have a1 : K' * (K' + r - 1) = K' * K' + K' * r - K' := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_one]
  have a2 : (K' + r) * (K' + r - 1) = K' * K' + 2 * (K' * r) + r * r - K' - r := by
    rw [Int.mul_sub, Int.mul_one, Int.add_mul, Int.mul_add, Int.mul_add]
    have hcm : r * K' = K' * r := Int.mul_comm r K'
    omega
  have a3 : K' * (K' + 1) = K' * K' + K' := by rw [Int.mul_add, Int.mul_one]
  have a4 : r * (r - 1) = r * r - r := by rw [Int.mul_sub, Int.mul_one]
  have a5 : 2 * K' * (q - 1) = 2 * (q * K') - 2 * K' := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 2 K' q, Int.mul_comm K' q]
  have a6 : 2 * r * (q - 1) = 2 * (r * (q - 1)) := Int.mul_assoc 2 r (q - 1)
  omega
