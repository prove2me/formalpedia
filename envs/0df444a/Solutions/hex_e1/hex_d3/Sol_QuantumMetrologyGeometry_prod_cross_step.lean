-- Prove2me | solution 1 for QuantumMetrologyGeometry.prod_cross_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:28:04.514732+00:00
-- url     : https://prove2.me/submissions/274e50af-6e0e-4a47-b725-170d077c5b66

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
import Theorems.hex_60.hex_09.Thm_QuantumMetrologyGeometry_int_mul_self_nonneg

open QuantumMetrologyGeometry

theorem solution (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : c * c ≤ a * b) :
    ∀ l : List (Int × Int), allPairsProdGe c l →
      2 * (Int.ofNat l.length) * (c * c) ≤ a * sumSnd l + b * sumFst l
  | [], _ => by simp [sumSnd, sumFst]
  | (x, y) :: rest, ⟨hx, hy, hxy, hrest⟩ => by
      simp only [List.length_cons, sumSnd, sumFst]
      have ih := solution a b c ha hb hc hab rest hrest
      have hsq : 0 ≤ (a * y - b * x) * (a * y - b * x) := int_mul_self_nonneg (a * y - b * x)
      have hamgm : 4 * (a * b) * (x * y) ≤ (a * y + b * x) * (a * y + b * x) := by grind
      have hcc_nonneg : 0 ≤ c * c := Int.mul_nonneg hc hc
      have h1 : (c * c) * (c * c) ≤ (a * b) * (c * c) :=
        Int.mul_le_mul_of_nonneg_right hab hcc_nonneg
      have hab_nonneg : 0 ≤ a * b := Int.mul_nonneg ha hb
      have h2 : (a * b) * (c * c) ≤ (a * b) * (x * y) :=
        Int.mul_le_mul_of_nonneg_left hxy hab_nonneg
      have hsum_nonneg : 0 ≤ a * y + b * x := by
        have h1' := Int.mul_nonneg ha hy
        have h2' := Int.mul_nonneg hb hx
        omega
      have h2cc : 2 * (c * c) ≤ a * y + b * x := by
        by_cases hok : 2 * (c * c) ≤ a * y + b * x
        · exact hok
        · have hlt : a * y + b * x < 2 * (c * c) := by omega
          have h2cc_pos : 0 < 2 * (c * c) := by omega
          have hs1 : (a * y + b * x) * (a * y + b * x) ≤ (a * y + b * x) * (2 * (c * c)) :=
            Int.mul_le_mul_of_nonneg_left (by omega) hsum_nonneg
          have hs2 : (a * y + b * x) * (2 * (c * c)) < (2 * (c * c)) * (2 * (c * c)) :=
            Int.mul_lt_mul_of_pos_right hlt h2cc_pos
          have h4eq : 4 * (a * b) * (x * y) = 4 * ((a * b) * (x * y)) := by grind
          have hc4eq : (2 * (c * c)) * (2 * (c * c)) = 4 * ((c * c) * (c * c)) := by grind
          omega
      have hlen : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
      rw [hlen]
      have hd1 : a * (y + sumSnd rest) = a * y + a * sumSnd rest := by grind
      have hd2 : b * (x + sumFst rest) = b * x + b * sumFst rest := by grind
      have hd3 : 2 * (Int.ofNat rest.length + 1) * (c * c) =
          2 * Int.ofNat rest.length * (c * c) + 2 * (c * c) := by grind
      omega
