-- Prove2me | solution 2 for QuantumGeneRegulation.T34_finite_g_dephasing_nogo_resonant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:10:55.251833+00:00
-- url     : https://prove2.me/submissions/008cf420-8171-4786-bf7a-1a20ea0852b7

theorem solution (A g : Int) (hA : 2 ≤ A) (hg : 0 ≤ g) :
    A + 2 * g + 2 ≤ 2 * (1 + g) * (A + 2 * g) + 2 * A := by
  have h1 : 2 * (1 + g) * (A + 2 * g) + 2 * A - (A + 2 * g + 2) =
            3 * A - 2 + 2 * g * (A + 2 * g + 1) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_one]
    have e1 : 2 * g * A = 2 * (g * A) := Int.mul_assoc 2 g A
    have e2 : 2 * g * (2 * g) = 4 * (g * g) := by
      rw [Int.mul_assoc, ← Int.mul_assoc g 2 g, Int.mul_comm g 2, Int.mul_assoc 2 g g, ← Int.mul_assoc 2 2]; rfl
    rw [e1, e2]
    omega
  have hnn : 0 ≤ 2 * g * (A + 2 * g + 1) := Int.mul_nonneg (by omega) (by omega)
  omega
