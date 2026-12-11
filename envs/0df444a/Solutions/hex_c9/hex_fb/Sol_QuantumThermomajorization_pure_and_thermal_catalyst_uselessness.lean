-- Prove2me | solution 1 for QuantumThermomajorization.pure_and_thermal_catalyst_uselessness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:26:20.618637+00:00
-- url     : https://prove2.me/submissions/b003e5cc-7665-497c-890a-0a372883b3f2

import Theorems.hex_58.hex_cf.Thm_QuantumThermomajorization_mul_pos_int

open QuantumThermomajorization

theorem solution (rn rd cn cd : Int)
    (hrd : 0 < rd) (hR : rd < rn) (hcn : 0 < cn) (hC : cn ≤ cd) :
    let D := rd * cd + cn * (rn - 2 * rd)
    -- Denominator is strictly positive for every non-Gibbs catalyst (even when cn = cd):
    0 < D ∧
    -- If C_* = 1 (cn = cd), numerator equals strictly positive denominator D (exact ratio 1):
    (cn = cd → rn * cd - cn * rd = D) ∧
    -- And numerator >= D (ceiling >= 1) with exact excess (cd - cn)*(rn - rd) >= 0:
    (rn * cd - cn * rd) - D = (cd - cn) * (rn - rd) ∧
    0 ≤ (cd - cn) * (rn - rd) := by
  have h1 : 0 ≤ rd * (cd - cn) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 < cn * (rn - rd) := mul_pos_int hcn (by omega)
  have hD : rd * cd + cn * (rn - 2 * rd) = rd * (cd - cn) + cn * (rn - rd) := by grind
  have hnn : 0 ≤ (cd - cn) * (rn - rd) := Int.mul_nonneg (by omega) (by omega)
  refine ⟨by omega, fun h => by rw [h]; grind, by grind, hnn⟩
