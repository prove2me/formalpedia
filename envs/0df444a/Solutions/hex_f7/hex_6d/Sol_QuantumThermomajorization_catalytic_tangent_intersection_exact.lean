-- Prove2me | solution 1 for QuantumThermomajorization.catalytic_tangent_intersection_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:25:47.507682+00:00
-- url     : https://prove2.me/submissions/85af029f-f9b9-44e3-bfe3-a5bdf8478808

import Theorems.hex_58.hex_cf.Thm_QuantumThermomajorization_mul_pos_int

open QuantumThermomajorization

theorem solution (rn rd cn cd : Int)
    (hrd : 0 < rd) (hR : rd < rn) (hcn : 0 < cn) (hC : cn ≤ cd) :
    let D := rd * cd + cn * (rn - 2 * rd)
    let theta_num := cn * (rn - rd)
    0 < D ∧
    0 ≤ theta_num ∧
    theta_num ≤ D ∧
    -- Branch 1 cleared numerator: (theta_num * cd + (D - theta_num) * cn) = cn * (rn * cd - cn * rd)
    theta_num * cd + (D - theta_num) * cn = cn * (rn * cd - cn * rd) ∧
    -- Branch 2 cleared numerator: (theta_num * rd + (D - theta_num) * rn) = rd * (rn * cd - cn * rd)
    theta_num * rd + (D - theta_num) * rn = rd * (rn * cd - cn * rd) := by
  have h1 : 0 < rd * (cd - cn) + cn * (rn - rd) := by
    have ha : 0 ≤ rd * (cd - cn) := Int.mul_nonneg (by omega) (by omega)
    have hb : 0 < cn * (rn - rd) := mul_pos_int hcn (by omega)
    omega
  have hD_eq : rd * cd + cn * (rn - 2 * rd) = rd * (cd - cn) + cn * (rn - rd) := by grind
  have h2 : 0 ≤ rd * (cd - cn) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 < cn * (rn - rd) := mul_pos_int hcn (by omega)
  refine ⟨by omega, by omega, by omega, by grind, by grind⟩
