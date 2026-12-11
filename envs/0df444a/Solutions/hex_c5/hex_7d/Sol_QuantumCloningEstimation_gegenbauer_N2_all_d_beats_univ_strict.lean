-- Prove2me | solution 1 for QuantumCloningEstimation.gegenbauer_N2_all_d_beats_univ_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:18:22.12604+00:00
-- url     : https://prove2.me/submissions/d3aefa2f-3d94-4aba-bc34-7efafada42fb

theorem solution (d : Int) (hd : 2 ≤ d) :
    (36 * (d + 2) * (d + 2) - 4 * (d + 2) * (d + 4) * 3 = 24 * (d + 1) * (d + 2)) ∧
    (6 * (d + 1) * (d + 2) > 36) := by
  refine ⟨by grind, ?_⟩
  have h1 : 0 ≤ (d - 2) * (d + 5) := Int.mul_nonneg (by omega) (by omega)
  have h2 : (d + 1) * (d + 2) - 12 = (d - 2) * (d + 5) := by grind
  have h3 : 6 * (d + 1) * (d + 2) = 6 * ((d + 1) * (d + 2)) := by grind
  omega
