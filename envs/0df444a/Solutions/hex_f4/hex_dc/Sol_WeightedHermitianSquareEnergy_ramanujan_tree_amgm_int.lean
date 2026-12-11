-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.ramanujan_tree_amgm_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:54:43.707431+00:00
-- url     : https://prove2.me/submissions/852424c6-3b21-4479-b070-f77e6c03f7f6

theorem solution (b x y : Int) :
    4 * b * (x * y) <= (x + b * y) * (x + b * y) := by
  have hsq : 0 <= (x - b * y) * (x - b * y) := by
    cases Int.le_total 0 (x - b * y) with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have hn : 0 <= -(x - b * y) := by omega
      have hp : 0 <= (-(x - b * y)) * (-(x - b * y)) := Int.mul_nonneg hn hn
      rw [Int.neg_mul_neg] at hp
      exact hp
  have hexp1 : (x + b * y) * (x + b * y) = x * x + 2 * (b * (x * y)) + (b * y) * (b * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : x * (b * y) = b * (x * y) := by
      rw [← Int.mul_assoc, Int.mul_comm x b, Int.mul_assoc]
    have c2 : b * y * x = b * (x * y) := by
      rw [Int.mul_assoc, Int.mul_comm y x]
    omega
  have hexp2 : (x - b * y) * (x - b * y) = x * x - 2 * (b * (x * y)) + (b * y) * (b * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : x * (b * y) = b * (x * y) := by
      rw [← Int.mul_assoc, Int.mul_comm x b, Int.mul_assoc]
    have c2 : b * y * x = b * (x * y) := by
      rw [Int.mul_assoc, Int.mul_comm y x]
    omega
  have h4 : 4 * b * (x * y) = 4 * (b * (x * y)) := Int.mul_assoc 4 b (x * y)
  omega
