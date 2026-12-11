-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.young_fourth_power_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:05:45.12711+00:00
-- url     : https://prove2.me/submissions/926d94c0-8eac-4a0f-9317-3f442113fb31

theorem solution (A B : Int) :
    4 * (A * A * A) * B <= 3 * (A * A * A * A) + B * B * B * B := by
  have h1 : 0 <= (A * A - B * B) * (A * A - B * B) := by
    by_cases h : 0 <= A * A - B * B
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h1e : (A * A - B * B) * (A * A - B * B) =
      A * A * A * A - 2 * (A * A * (B * B)) + B * B * B * B := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ca : A * A * (A * A) = A * A * A * A := (Int.mul_assoc (A * A) A A).symm
    have cb : B * B * (B * B) = B * B * B * B := (Int.mul_assoc (B * B) B B).symm
    have cc : B * B * (A * A) = A * A * (B * B) := Int.mul_comm (B * B) (A * A)
    omega
  have h2 : 0 <= (A - B) * (A - B) := by
    by_cases h : 0 <= A - B
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h2e : (A - B) * (A - B) = A * A - 2 * (A * B) + B * B := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have cc : B * A = A * B := Int.mul_comm B A
    omega
  have hA2 : 0 <= A * A := by
    by_cases h : 0 <= A
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h3 : 0 <= (A * A) * (A * A - 2 * (A * B) + B * B) :=
    Int.mul_nonneg hA2 (by omega)
  have h3e : (A * A) * (A * A - 2 * (A * B) + B * B) =
      A * A * A * A - 2 * ((A * A * A) * B) + A * A * (B * B) := by
    rw [Int.mul_add, Int.mul_sub]
    have ca : A * A * (A * A) = A * A * A * A := (Int.mul_assoc (A * A) A A).symm
    have cb : A * A * (2 * (A * B)) = 2 * ((A * A * A) * B) := by
      calc A * A * (2 * (A * B)) = 2 * (A * A * (A * B)) := by
            rw [← Int.mul_assoc, Int.mul_comm (A * A) 2, Int.mul_assoc]
        _ = 2 * ((A * A * A) * B) := by rw [← Int.mul_assoc (A * A) A B]
    omega
  have h4 : 4 * (A * A * A) * B = 4 * ((A * A * A) * B) := Int.mul_assoc 4 _ B
  omega
