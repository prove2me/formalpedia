-- Prove2me | solution 1 for QuantumCoherenceGeometry.d4_real_mio_golden_ratio_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:24:31.253216+00:00
-- url     : https://prove2.me/submissions/73a14e9d-6c06-4057-85d9-fbe834b8e58b

import Theorems.hex_e9.hex_a2.Thm_QuantumCoherenceGeometry_sq_nonneg_int

open QuantumCoherenceGeometry

theorem solution (a b c Z lam : Int)
    (hsum : a + b = Z) (hgeom : c * c = a * b) :
    a * a + b * b + 2 * (c * c) = Z * Z ∧
    2 * a * b - 2 * (c * c) = 0 ∧
    5 * (Z * Z) - (2 * (b + 2 * c) - Z) * (2 * (b + 2 * c) - Z)
      = 4 * ((b - a - c) * (b - a - c)) ∧
    (2 * (b + 2 * c) - Z) * (2 * (b + 2 * c) - Z) ≤ 5 * (Z * Z) ∧
    lam * lam * lam * lam - 6 * (lam * lam) + 5
      = (lam * lam - 5) * (lam * lam - 1) := by
  have hsq : 0 ≤ (b - a - c) * (b - a - c) := sq_nonneg_int (b - a - c)
  have hid : 5 * (Z * Z) - (2 * (b + 2 * c) - Z) * (2 * (b + 2 * c) - Z)
      = 4 * ((b - a - c) * (b - a - c)) := by grind
  exact ⟨by grind, by grind, hid, by omega, by grind⟩
