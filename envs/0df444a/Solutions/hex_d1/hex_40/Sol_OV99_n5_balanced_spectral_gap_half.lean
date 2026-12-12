-- Prove2me | solution 1 for OV99.n5_balanced_spectral_gap_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:57:53.199721+00:00
-- url     : https://prove2.me/submissions/1a31ab4b-95d9-4acb-b01b-aeb78d6fc894

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_30.hex_2b.Thm_OV99_ring_eq_of_norm

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) (hle : 3 * p ≤ 2 * q) :
    let d1 := 11 * q - 4 * p
    let d2 := 16 * q * q - 4 * p * q - 5 * p * p
    let num := (2 * q - 3 * p) * (12 * q * q + 47 * p * q - 10 * p * p)
    2 * (5 * (4 * q - p) * d2 - 5 * (4 * q - p) * q * d1) - d1 * d2 = num ∧
    0 < d1 ∧ 0 < d2 ∧ 0 ≤ num ∧ (num = 0 ↔ 3 * p = 2 * q) := by
  have hid :
      2 * (5 * (4 * q - p) * (16 * q * q - 4 * p * q - 5 * p * p) -
           5 * (4 * q - p) * q * (11 * q - 4 * p)) -
      (11 * q - 4 * p) * (16 * q * q - 4 * p * q - 5 * p * p) =
      (2 * q - 3 * p) * (12 * q * q + 47 * p * q - 10 * p * p) := by
    let env : Nat → Int | 0 => p | 1 => q | _ => 0
    let vp := RExpr.var 0; let vq := RExpr.var 1
    let a := RExpr.add; let s := RExpr.sub; let m := RExpr.mul
    let d1 := s (m (RExpr.const 11) vq) (m (RExpr.const 4) vp)
    let d2 := s (s (m (m (RExpr.const 16) vq) vq) (m (m (RExpr.const 4) vp) vq)) (m (m (RExpr.const 5) vp) vp)
    let f4 := s (m (RExpr.const 4) vq) vp
    let eL := s (m (RExpr.const 2) (s (m (m (RExpr.const 5) f4) d2) (m (m (m (RExpr.const 5) f4) vq) d1)))
                (m d1 d2)
    let eR := m (s (m (RExpr.const 2) vq) (m (RExpr.const 3) vp))
                (s (a (m (m (RExpr.const 12) vq) vq) (m (m (RExpr.const 47) vp) vq)) (m (m (RExpr.const 10) vp) vp))
    exact ring_eq_of_norm env eL eR (by decide)
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hpq : 0 ≤ p * q := Int.mul_nonneg hp (by omega)
  have hpleq : p ≤ q := by omega
  have hp2_le_pq : p * p ≤ p * q := Int.mul_le_mul_of_nonneg_left hpleq hp
  have hpq_le_q2 : p * q ≤ q * q := Int.mul_le_mul_of_nonneg_right hpleq (by omega)
  have hd2_pos : 0 < 16 * q * q - 4 * p * q - 5 * p * p := by
    have : 16 * q * q = 16 * (q * q) := Int.mul_assoc 16 q q
    have : 4 * p * q = 4 * (p * q) := Int.mul_assoc 4 p q
    have : 5 * p * p = 5 * (p * p) := Int.mul_assoc 5 p p
    omega
  have hf2_pos : 0 < 12 * q * q + 47 * p * q - 10 * p * p := by
    have : 12 * q * q = 12 * (q * q) := Int.mul_assoc 12 q q
    have : 47 * p * q = 47 * (p * q) := Int.mul_assoc 47 p q
    have : 10 * p * p = 10 * (p * p) := Int.mul_assoc 10 p p
    omega
  have hnn : 0 ≤ (2 * q - 3 * p) * (12 * q * q + 47 * p * q - 10 * p * p) :=
    Int.mul_nonneg (by omega) (by omega)
  refine ⟨hid, by omega, hd2_pos, hnn, ?_⟩
  constructor
  · intro heq
    rcases Int.lt_or_eq_of_le (show 0 ≤ 2 * q - 3 * p by omega) with hgt | hz
    · have := Int.mul_pos hgt hf2_pos; omega
    · omega
  · intro h32
    have h0 : 2 * q - 3 * p = 0 := by omega
    rw [h0]
    exact Int.zero_mul _
