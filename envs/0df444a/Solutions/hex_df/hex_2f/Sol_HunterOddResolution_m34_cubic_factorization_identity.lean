-- Prove2me | solution 1 for HunterOddResolution.m34_cubic_factorization_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:52:05.927239+00:00
-- url     : https://prove2.me/submissions/acb4611b-92af-43cf-94c7-3a7cab8b40ff

theorem solution (x : Int) :
    let y := 2 * x + x * x
    y * y * y - 12 * y - 20 = (x * x * x - 2) * (x * x * x + 6 * x * x + 12 * x + 10) := by
  dsimp only
  -- Verify via degree-6 Lagrange/basis expansion (zero Classical.choice):
  have hsq : (2 * x + x * x) * (2 * x + x * x) = 4 * (x * x) + 4 * (x * (x * x)) + x * (x * (x * x)) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    have e1 : 2 * (x * (2 * x)) = 4 * (x * x) := by
      rw [Int.mul_left_comm x 2 x, ← Int.mul_assoc 2 2]; rfl
    have e3 : x * (x * (2 * x)) = 2 * (x * (x * x)) := by
      rw [Int.mul_left_comm x 2 x, Int.mul_left_comm x 2 (x * x)]
    rw [e1, e3]
    have e5 : 2 * (x * (x * x)) + 2 * (x * (x * x)) = 4 * (x * (x * x)) := by
      rw [← Int.add_mul]; rfl
    rw [Int.add_assoc (4 * (x * x)), ← Int.add_assoc (2 * (x * (x * x))), e5, ← Int.add_assoc]
  rw [hsq]
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_assoc]
  have m1 : 4 * (x * (x * (2 * x))) = 8 * (x * (x * x)) := by
    rw [Int.mul_left_comm x 2 x, Int.mul_left_comm x 2 (x * x), ← Int.mul_assoc 4 2]; rfl
  have m2 : 4 * (x * (x * (x * (2 * x)))) = 8 * (x * (x * (x * x))) := by
    rw [Int.mul_left_comm x 2 x, Int.mul_left_comm x 2 (x * x), Int.mul_left_comm x 2 (x * (x * x)),
        ← Int.mul_assoc 4 2]; rfl
  have m3 : x * (x * (x * (x * (2 * x)))) = 2 * (x * (x * (x * (x * x)))) := by
    rw [Int.mul_left_comm x 2 x, Int.mul_left_comm x 2 (x * x), Int.mul_left_comm x 2 (x * (x * x)),
        Int.mul_left_comm x 2 (x * (x * (x * x)))]
  have m4 : 12 * (2 * x) = 24 * x := by rw [← Int.mul_assoc]; rfl
  have r1 : x * (x * (x * (6 * (x * x)))) = 6 * (x * (x * (x * (x * x)))) := by
    rw [Int.mul_left_comm x 6, Int.mul_left_comm x 6, Int.mul_left_comm x 6]
  have r2 : x * (x * (x * (12 * x))) = 12 * (x * (x * (x * x))) := by
    rw [Int.mul_left_comm x 12, Int.mul_left_comm x 12, Int.mul_left_comm x 12]
  have r3 : x * (x * (x * 10)) = 10 * (x * (x * x)) := by
    rw [Int.mul_comm x 10, Int.mul_left_comm x 10, Int.mul_left_comm x 10]
  have r4 : 2 * (6 * (x * x)) = 12 * (x * x) := by rw [← Int.mul_assoc]; rfl
  have r5 : 2 * (12 * x) = 24 * x := by rw [← Int.mul_assoc]; rfl
  have r6 : (2 : Int) * 10 = 20 := rfl
  rw [m1, m2, m3, m4, r1, r2, r3, r4, r5, r6]
  have g5 : 4 * (x * (x * (x * (x * x)))) + 2 * (x * (x * (x * (x * x))))
            = 6 * (x * (x * (x * (x * x)))) := by rw [← Int.add_mul]; rfl
  have g4 : 8 * (x * (x * (x * x))) + 4 * (x * (x * (x * x)))
            = 12 * (x * (x * (x * x))) := by rw [← Int.add_mul]; rfl
  have g3 : 10 * (x * (x * x)) + -(2 * (x * (x * x))) = 8 * (x * (x * x)) := by
    rw [← Int.sub_eq_add_neg, ← Int.sub_mul]; rfl
  simp only [Int.sub_eq_add_neg, Int.neg_add]
  calc
    8 * (x * (x * x)) + 8 * (x * (x * (x * x))) + 2 * (x * (x * (x * (x * x)))) +
        (4 * (x * (x * (x * x))) + 4 * (x * (x * (x * (x * x)))) + x * (x * (x * (x * (x * x))))) +
        (-(24 * x) + -(12 * (x * x))) + -20
      = x * (x * (x * (x * (x * x))))
        + (4 * (x * (x * (x * (x * x)))) + 2 * (x * (x * (x * (x * x)))))
        + (8 * (x * (x * (x * x))) + 4 * (x * (x * (x * x))))
        + 8 * (x * (x * x)) + -(12 * (x * x)) + -(24 * x) + -20 := by
          simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
    _ = x * (x * (x * (x * (x * x))))
        + 6 * (x * (x * (x * (x * x))))
        + 12 * (x * (x * (x * x)))
        + (10 * (x * (x * x)) + -(2 * (x * (x * x)))) + -(12 * (x * x)) + -(24 * x) + -20 := by
          rw [g5, g4, ← g3]
    _ = x * (x * (x * (x * (x * x)))) + -(2 * (x * (x * x)))
        + (6 * (x * (x * (x * (x * x)))) + -(12 * (x * x)))
        + (12 * (x * (x * (x * x))) + -(24 * x))
        + (10 * (x * (x * x)) + -20) := by
          simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
