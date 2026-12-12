-- Prove2me | solution 1 for OV99.n5_balanced_subcase_311_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:57:36.467845+00:00
-- url     : https://prove2.me/submissions/14da07ff-4a1d-4054-a8be-c4b0382b931d

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_30.hex_2b.Thm_OV99_ring_eq_of_norm
import Theorems.hex_57.hex_cd.Thm_OV99_sq_nonneg

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (p q : Int) (hq : 0 < q)
    (hle4 : p * p ≤ 4 * (q * q)) (hne : 2 * (p * p) ≠ 3 * (q * q)) :
    let r2 := p * p
    let q2 := q * q
    let d1 := 24 * q2 - r2
    let d2 := (2 * r2 - 3 * q2) * (2 * r2 - 3 * q2)
    10 * (18 * q2 * d2 + 2 * (6 * q2 + r2) * q2 * d1) - 17 * d1 * d2 =
      (4 * q2 - r2) * (207 * q2 * q2 + 864 * r2 * q2 - 68 * r2 * r2) ∧
    0 < d1 ∧ 0 < d2 ∧
    0 < 207 * q2 * q2 + 864 * r2 * q2 - 68 * r2 * r2 ∧
    0 ≤ (4 * q2 - r2) * (207 * q2 * q2 + 864 * r2 * q2 - 68 * r2 * r2) ∧
    ((4 * q2 - r2) * (207 * q2 * q2 + 864 * r2 * q2 - 68 * r2 * r2) = 0 ↔ r2 = 4 * q2) := by
  have hr2 : 0 ≤ p * p := sq_nonneg p
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq4 : 0 < (q * q) * (q * q) := Int.mul_pos hq2 hq2
  have hd2_pos : 0 < (2 * (p * p) - 3 * (q * q)) * (2 * (p * p) - 3 * (q * q)) := by
    rcases Int.lt_trichotomy (2 * (p * p) - 3 * (q * q)) 0 with hlt | heq | hgt
    · exact Int.mul_pos_of_neg_of_neg hlt hlt
    · omega
    · exact Int.mul_pos hgt hgt
  have hid :
      10 * (18 * (q * q) * ((2 * (p * p) - 3 * (q * q)) * (2 * (p * p) - 3 * (q * q))) +
            2 * (6 * (q * q) + p * p) * (q * q) * (24 * (q * q) - p * p)) -
      17 * (24 * (q * q) - p * p) * ((2 * (p * p) - 3 * (q * q)) * (2 * (p * p) - 3 * (q * q))) =
      (4 * (q * q) - p * p) * (207 * (q * q) * (q * q) + 864 * (p * p) * (q * q) - 68 * (p * p) * (p * p)) := by
    let env : Nat → Int | 0 => p * p | 1 => q * q | _ => 0
    let vr := RExpr.var 0; let vq := RExpr.var 1
    let a := RExpr.add; let s := RExpr.sub; let m := RExpr.mul
    let d1 := s (m (RExpr.const 24) vq) vr
    let b := s (m (RExpr.const 2) vr) (m (RExpr.const 3) vq)
    let d2 := m b b
    let eL := s (m (RExpr.const 10) (a (m (m (RExpr.const 18) vq) d2)
      (m (m (m (RExpr.const 2) (a (m (RExpr.const 6) vq) vr)) vq) d1)))
      (m (m (RExpr.const 17) d1) d2)
    let eR := m (s (m (RExpr.const 4) vq) vr)
      (s (a (m (m (RExpr.const 207) vq) vq) (m (m (RExpr.const 864) vr) vq))
         (m (m (RExpr.const 68) vr) vr))
    exact ring_eq_of_norm env eL eR (by decide)
  -- Positivity of 207 q^4 + 864 r^2 q^2 - 68 r^4 = 207 q^4 + r^2 * (864 q^2 - 68 r^2)
  have hquad_pos : 0 < 207 * (q * q) * (q * q) + 864 * (p * p) * (q * q) - 68 * (p * p) * (p * p) := by
    have hfac : 207 * (q * q) * (q * q) + 864 * (p * p) * (q * q) - 68 * (p * p) * (p * p) =
        207 * ((q * q) * (q * q)) + (p * p) * (864 * (q * q) - 68 * (p * p)) := by
      let env : Nat → Int | 0 => p * p | 1 => q * q | _ => 0
      let vr := RExpr.var 0; let vq := RExpr.var 1
      let a := RExpr.add; let s := RExpr.sub; let m := RExpr.mul
      exact ring_eq_of_norm env
        (s (a (m (m (RExpr.const 207) vq) vq) (m (m (RExpr.const 864) vr) vq)) (m (m (RExpr.const 68) vr) vr))
        (a (m (RExpr.const 207) (m vq vq)) (m vr (s (m (RExpr.const 864) vq) (m (RExpr.const 68) vr)))) (by decide)
    have hinner : 0 ≤ 864 * (q * q) - 68 * (p * p) := by omega
    have hprod : 0 ≤ (p * p) * (864 * (q * q) - 68 * (p * p)) := Int.mul_nonneg hr2 hinner
    omega
  have hnn : 0 ≤ (4 * (q * q) - p * p) * (207 * (q * q) * (q * q) + 864 * (p * p) * (q * q) - 68 * (p * p) * (p * p)) :=
    Int.mul_nonneg (by omega) (by omega)
  refine ⟨hid, by omega, hd2_pos, hquad_pos, hnn, ?_⟩
  constructor
  · intro heq
    rcases Int.lt_or_eq_of_le (show 0 ≤ 4 * (q * q) - p * p by omega) with hgt | hz
    · have := Int.mul_pos hgt hquad_pos; omega
    · omega
  · intro h4; rw [h4]; simp
