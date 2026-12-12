-- Prove2me | solution 1 for TrifferentV2.artanh_partial_sum_monotone_and_geometric_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:35:03.331155+00:00
-- url     : https://prove2.me/submissions/5fce49b4-9d8c-48a0-8250-73012f999283

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_35.hex_83.Thm_TrifferentV2_geomSumSq_identity
import Theorems.hex_1f.hex_4b.Thm_TrifferentV2_oddProd_pos

open TrifferentV2 TrifferentV2.F9

theorem solution
    (u v q m : Nat) (hu : 0 < u) (huv : u < v) (hm : m ≥ 1) :
    0 < artanhTailNum u v q m ∧
    (2 * q + 1) * (v ^ 2 - u ^ 2) * artanhTailNum u v q m <
      2 * oddProd q m * u ^ (2 * q + 1) * v ^ (2 * m) := by
  -- First prove the exact termwise upper bound via geomSumSq for ALL m : Nat
  have hle_geom : ∀ k : Nat,
      (2 * q + 1) * artanhTailNum u v q k ≤
        2 * oddProd q k * u ^ (2 * q + 1) * geomSumSq u v k := by
    intro k
    induction k with
    | zero => simp [artanhTailNum, geomSumSq]
    | succ k ih =>
      simp only [artanhTailNum, oddProd, geomSumSq]
      have hterm1 : (2 * q + 1) * (artanhTailNum u v q k * ((2 * (q + k) + 1) * v ^ 2)) ≤
          2 * (oddProd q k * (2 * (q + k) + 1)) * u ^ (2 * q + 1) * (geomSumSq u v k * v ^ 2) := by
        have hmul := Nat.mul_le_mul_right ((2 * (q + k) + 1) * v ^ 2) ih
        calc (2 * q + 1) * (artanhTailNum u v q k * ((2 * (q + k) + 1) * v ^ 2))
            = (2 * q + 1) * artanhTailNum u v q k * ((2 * (q + k) + 1) * v ^ 2) := by grind
          _ ≤ 2 * oddProd q k * u ^ (2 * q + 1) * geomSumSq u v k * ((2 * (q + k) + 1) * v ^ 2) := hmul
          _ = 2 * (oddProd q k * (2 * (q + k) + 1)) * u ^ (2 * q + 1) * (geomSumSq u v k * v ^ 2) := by grind
      have hterm2 : (2 * q + 1) * (2 * oddProd q k * u ^ (2 * (q + k) + 1)) ≤
          2 * (oddProd q k * (2 * (q + k) + 1)) * u ^ (2 * q + 1) * u ^ (2 * k) := by
        have hpow : u ^ (2 * (q + k) + 1) = u ^ (2 * q + 1) * u ^ (2 * k) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow]
        have hle_q : 2 * q + 1 ≤ 2 * (q + k) + 1 := by omega
        have hmul := Nat.mul_le_mul_right (2 * oddProd q k * u ^ (2 * q + 1) * u ^ (2 * k)) hle_q
        calc (2 * q + 1) * (2 * oddProd q k * (u ^ (2 * q + 1) * u ^ (2 * k)))
            = (2 * q + 1) * (2 * oddProd q k * u ^ (2 * q + 1) * u ^ (2 * k)) := by grind
          _ ≤ (2 * (q + k) + 1) * (2 * oddProd q k * u ^ (2 * q + 1) * u ^ (2 * k)) := hmul
          _ = 2 * (oddProd q k * (2 * (q + k) + 1)) * u ^ (2 * q + 1) * u ^ (2 * k) := by grind
      calc (2 * q + 1) * (artanhTailNum u v q k * ((2 * (q + k) + 1) * v ^ 2) +
              2 * oddProd q k * u ^ (2 * (q + k) + 1))
          = (2 * q + 1) * (artanhTailNum u v q k * ((2 * (q + k) + 1) * v ^ 2)) +
            (2 * q + 1) * (2 * oddProd q k * u ^ (2 * (q + k) + 1)) := Nat.mul_add _ _ _
        _ ≤ 2 * (oddProd q k * (2 * (q + k) + 1)) * u ^ (2 * q + 1) * (geomSumSq u v k * v ^ 2) +
            2 * (oddProd q k * (2 * (q + k) + 1)) * u ^ (2 * q + 1) * u ^ (2 * k) :=
              Nat.add_le_add hterm1 hterm2
        _ = 2 * (oddProd q k * (2 * (q + k) + 1)) * u ^ (2 * q + 1) *
              (geomSumSq u v k * v ^ 2 + u ^ (2 * k)) := (Nat.mul_add _ _ _).symm
  have hpos : 0 < artanhTailNum u v q m := by
    cases m with
    | zero => omega
    | succ m' =>
      simp only [artanhTailNum]
      have hp1 : 0 < oddProd q m' := oddProd_pos q m'
      have hp2 : 0 < u ^ (2 * (q + m') + 1) := Nat.pow_pos hu
      have hp3 : 0 < 2 * oddProd q m' * u ^ (2 * (q + m') + 1) :=
        Nat.mul_pos (Nat.mul_pos (by omega) hp1) hp2
      omega
  refine ⟨hpos, ?_⟩
  have hgeom := geomSumSq_identity u v m (Nat.le_of_lt huv)
  have hu2m_pos : 0 < u ^ (2 * m) := Nat.pow_pos hu
  have hlt_geom : (v ^ 2 - u ^ 2) * geomSumSq u v m < v ^ (2 * m) := by omega
  have hcoef_pos : 0 < 2 * oddProd q m * u ^ (2 * q + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (oddProd_pos q m)) (Nat.pow_pos hu)
  have h1 : (v ^ 2 - u ^ 2) * ((2 * q + 1) * artanhTailNum u v q m) ≤
            (v ^ 2 - u ^ 2) * (2 * oddProd q m * u ^ (2 * q + 1) * geomSumSq u v m) :=
    Nat.mul_le_mul_left (v ^ 2 - u ^ 2) (hle_geom m)
  have h2 : 2 * oddProd q m * u ^ (2 * q + 1) * ((v ^ 2 - u ^ 2) * geomSumSq u v m) <
            2 * oddProd q m * u ^ (2 * q + 1) * v ^ (2 * m) :=
    Nat.mul_lt_mul_of_pos_left hlt_geom hcoef_pos
  have hEq1 : (2 * q + 1) * (v ^ 2 - u ^ 2) * artanhTailNum u v q m =
              (v ^ 2 - u ^ 2) * ((2 * q + 1) * artanhTailNum u v q m) := by grind
  have hEq2 : (v ^ 2 - u ^ 2) * (2 * oddProd q m * u ^ (2 * q + 1) * geomSumSq u v m) =
              2 * oddProd q m * u ^ (2 * q + 1) * ((v ^ 2 - u ^ 2) * geomSumSq u v m) := by grind
  omega
