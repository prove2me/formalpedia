-- Prove2me | solution 1 for QuantumCRNT.T30_ring_L4_exact_gap_at_g_eq_3w
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:41:08.21357+00:00
-- url     : https://prove2.me/submissions/53d4a2eb-ba19-45e4-b485-eb6188cafee2

theorem solution (s : Int) :
    (-s) * (-s) + 3 * s * (-s) + 2 * (s * s) = 0 ∧
    (-s) * (-s) * (-s) + 6 * s * ((-s) * (-s)) + 17 * (s * s) * (-s) + 12 * (s * s * s) = 0 := by
  have h1 : (-s) * (-s) = s * s := Int.neg_mul_neg s s
  have h2 : (s * s) * (-s) = -(s * s * s) := Int.mul_neg (s * s) s
  have h3 : 3 * s * (-s) = -(3 * (s * s)) := by
    rw [Int.mul_neg]; congr 1; ac_rfl
  have h4 : 6 * s * (s * s) = 6 * (s * s * s) := by ac_rfl
  have h5 : 17 * (s * s) * (-s) = -(17 * (s * s * s)) := by
    rw [Int.mul_neg]; congr 1; ac_rfl
  refine ⟨?_, ?_⟩
  · rw [h1, h3]; omega
  · rw [h1, h2, h4, h5]; omega
