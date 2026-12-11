-- Prove2me | solution 1 for QuantumThermomajorization.eto_subset_polytope_T1k_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:27:26.915213+00:00
-- url     : https://prove2.me/submissions/a471321f-4037-4591-9edb-a5c166e027bd

theorem solution (g1 gk P D S : Int)
    (hkle : gk ≤ g1) (hbound : S ≤ D - P) :
    gk * D + (g1 - gk) * S ≤ g1 * D - (g1 - gk) * P ∧
    gk * D + (g1 - gk) * (D - P) = g1 * D - (g1 - gk) * P := by
  have hnn : 0 ≤ (g1 - gk) * ((D - P) - S) := Int.mul_nonneg (by omega) (by omega)
  have hdiff : (g1 * D - (g1 - gk) * P) - (gk * D + (g1 - gk) * S)
      = (g1 - gk) * ((D - P) - S) := by grind
  exact ⟨by omega, by grind⟩
