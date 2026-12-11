-- Prove2me | solution 1 for QuantumEntanglementCatalysis.sharp_k2_d4_all_t_majorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:30:15.044363+00:00
-- url     : https://prove2.me/submissions/c73b9f7d-5d99-4542-acc7-1cefe205d503

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (a b : Int) (ha : 0 < a) (hb : 2 * a ≤ b) :
    let u1 := b * b * (b - a)
    let u2 := (b * b - 2 * a * a) * (b - a)
    let u3 := b * b * a
    let u4 := (b * b - 2 * a * a) * a
    let u5 := a * a * (b - a)
    let u7 := a * a * a
    let v1 := 2 * b * (b - a) * (b - a)
    let v2 := 2 * b * a * (b - a)
    let v3 := b * a * (b - a)
    let v5 := b * a * a
    -- Normalization of both tensor spectra to 2*b^3:
    (u1 + u2 + u3 + u4 + u5 + u5 + u7 + u7 = 2 * b * b * b) ∧
    (v1 + v2 + v3 + v3 + v5 + v5 = 2 * b * b * b) ∧
    -- m = 1:
    u1 ≤ v1 ∧
    -- m = 2 (both ordering branches u2 >= u3 and u3 >= u2):
    u1 + u2 ≤ v1 + v2 ∧
    u1 + u3 ≤ v1 + v2 ∧
    -- m = 3:
    u1 + u2 + u3 ≤ v1 + v2 + v3 ∧
    -- m = 4 (genuine expanded 4-term equality S_4(p x c) = S_4(q x c)):
    u1 + u2 + u3 + u4 = v1 + v2 + v3 + v3 ∧
    -- m = 5, 6, 7:
    u1 + u2 + u3 + u4 + u5 ≤ v1 + v2 + v3 + v3 + v5 ∧
    u1 + u2 + u3 + u4 + u5 + u5 ≤ v1 + v2 + v3 + v3 + v5 + v5 ∧
    u1 + u2 + u3 + u4 + u5 + u5 + u7 ≤ v1 + v2 + v3 + v3 + v5 + v5 := by
  have hbpos : 0 < b := by omega
  have hbma : 0 < b - a := by omega
  have hb2a : 0 ≤ b - 2 * a := by omega
  have ha2 : 0 < a * a := mul_pos_int ha ha
  have ha3 : 0 < a * a * a := mul_pos_int ha2 ha
  have hb2 : 0 < b * b := mul_pos_int hbpos hbpos
  have h1 : 0 ≤ b * (b - a) * (b - 2 * a) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hb2a
  have h2a : 0 < 2 * (a * a) * (b - a) := mul_pos_int (by omega) hbma
  have h2b : 0 ≤ b * b * (b - 2 * a) := Int.mul_nonneg (by omega) hb2a
  have h3 : 0 ≤ a * a * (b - 2 * a) := Int.mul_nonneg (by omega) hb2a
  have hm1 : 2 * b * (b - a) * (b - a) - b * b * (b - a) = b * (b - a) * (b - 2 * a) := by grind
  have hm2a : (2 * b * (b - a) * (b - a) + 2 * b * a * (b - a))
      - (b * b * (b - a) + (b * b - 2 * a * a) * (b - a)) = 2 * (a * a) * (b - a) := by grind
  have hm2b : (2 * b * (b - a) * (b - a) + 2 * b * a * (b - a))
      - (b * b * (b - a) + b * b * a) = b * b * (b - 2 * a) := by grind
  have hm3 : (2 * b * (b - a) * (b - a) + 2 * b * a * (b - a) + b * a * (b - a))
      - (b * b * (b - a) + (b * b - 2 * a * a) * (b - a) + b * b * a) = a * a * (b - 2 * a) := by grind
  have hm5 : (2 * b * (b - a) * (b - a) + 2 * b * a * (b - a) + b * a * (b - a) + b * a * (b - a) + b * a * a)
      - (b * b * (b - a) + (b * b - 2 * a * a) * (b - a) + b * b * a + (b * b - 2 * a * a) * a + a * a * (b - a))
      = a * a * a := by grind
  have hm6 : (2 * b * (b - a) * (b - a) + 2 * b * a * (b - a) + b * a * (b - a) + b * a * (b - a) + b * a * a + b * a * a)
      - (b * b * (b - a) + (b * b - 2 * a * a) * (b - a) + b * b * a + (b * b - 2 * a * a) * a + a * a * (b - a) + a * a * (b - a))
      = 2 * (a * a * a) := by grind
  have hm7 : (2 * b * (b - a) * (b - a) + 2 * b * a * (b - a) + b * a * (b - a) + b * a * (b - a) + b * a * a + b * a * a)
      - (b * b * (b - a) + (b * b - 2 * a * a) * (b - a) + b * b * a + (b * b - 2 * a * a) * a + a * a * (b - a) + a * a * (b - a) + a * a * a)
      = a * a * a := by grind
  refine ⟨by grind, by grind, by omega, by omega, by omega, by omega, by grind, by omega, by omega, by omega⟩
