-- Prove2me | solution 1 for QuantumThermomajorization.gpm_qubit_regime1_and_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:29:13.471195+00:00
-- url     : https://prove2.me/submissions/3136e0d8-bb3c-48de-86b7-0a307d9fe786

theorem solution (g1 g2 Z : Int)
    (hg2 : 0 < g2) (h12 : g2 ≤ g1) (hsum : g1 + g2 = Z) :
    -- M = g2 <= H = 2*g1*g2 / Z <=> g2*Z <= 2*g1*g2 <=> g2*(g1 - g2) >= 0:
    2 * g1 * g2 - g2 * Z = g2 * (g1 - g2) ∧
    g2 * Z ≤ 2 * g1 * g2 ∧
    -- Positivity of rho_1 at a* = (2*g1 - g2)/(2*g1), z* = g2/(2*g1):
    -- a*(1 - a*) - (z*)^2 = (2*g1 - g2)*g2/(4*g1^2) - g2^2/(4*g1^2) = 2*g2*(g1 - g2)/(4*g1^2) >= 0:
    (2 * g1 - g2) * g2 - g2 * g2 = 2 * g2 * (g1 - g2) ∧
    g2 * g2 ≤ (2 * g1 - g2) * g2 := by
  have hnn : 0 ≤ g2 * (g1 - g2) := Int.mul_nonneg (by omega) (by omega)
  have hnn2 : 0 ≤ 2 * g2 * (g1 - g2) := Int.mul_nonneg (by omega) (by omega)
  have hid1 : 2 * g1 * g2 - g2 * Z = g2 * (g1 - g2) := by grind
  have hid2 : (2 * g1 - g2) * g2 - g2 * g2 = 2 * g2 * (g1 - g2) := by grind
  exact ⟨hid1, by omega, hid2, by omega⟩
