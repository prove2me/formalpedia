-- Prove2me | solution 2 for QuantumCoherenceGeometry.dio_odd_d_parity_ceiling_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:23:35.571195+00:00
-- url     : https://prove2.me/submissions/ae31a82b-67cb-46f2-9bbb-98d1bf2b124a

theorem solution (d Z S : Int)
    (hd : 3 ≤ d) (hcs : Z * Z ≤ d * S) :
    (Z * Z - S) * d * (d - 1) ≤ (d - 1) * (d - 1) * (Z * Z) ∧
    (d - 1) * (d - 1) < d * (d - 1) := by
  have hdiff : (d - 1) * (d - 1) * (Z * Z) - (Z * Z - S) * d * (d - 1)
      = (d - 1) * (d * S - Z * Z) := by grind
  have hnn : 0 ≤ (d - 1) * (d * S - Z * Z) := Int.mul_nonneg (by omega) (by omega)
  have hgap : d * (d - 1) - (d - 1) * (d - 1) = d - 1 := by grind
  exact ⟨by omega, by omega⟩
