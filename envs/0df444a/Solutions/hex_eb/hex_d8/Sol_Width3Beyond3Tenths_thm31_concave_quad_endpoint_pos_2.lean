-- Prove2me | solution 2 for Width3Beyond3Tenths.thm31_concave_quad_endpoint_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:28:11.596891+00:00
-- url     : https://prove2.me/submissions/d357bf73-0df3-486a-a04a-3f7647f267ed

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_15.hex_96.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_left
import Theorems.hex_31.hex_c2.Thm_Width3Beyond3Tenths_mul_left_comm

open Width3Beyond3Tenths

theorem solution
    (A B C wlo w whi T : Int)
    (hC : 0 ≤ C) (h1 : wlo ≤ w) (h2 : w ≤ whi)
    (hlo : T < (A - wlo) * (B + C * wlo))
    (hhi : T < (A - whi) * (B + C * whi)) :
    T < (A - w) * (B + C * w) := by
  by_cases heq : wlo = whi
  · have : w = wlo := by omega
    rw [this]; exact hlo
  · let f := fun t : Int => (A - t) * (B + C * t) - T
    have expf : ∀ t : Int, (A - t) * (B + C * t) = A * B + (A * C - B) * t - C * (t * t) := by
      intro t
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.sub_mul,
          ← Int.mul_assoc A C t, mul_left_comm t C t, Int.mul_comm t B]
      omega
    have hq : (whi - wlo) * (w * w) + (whi - wlo) * ((w - wlo) * (whi - w)) =
        (whi - w) * (wlo * wlo) + (w - wlo) * (whi * whi) := by
      have p1 : (w - wlo) * (whi - w) = w * whi - w * w - wlo * whi + wlo * w := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have p2 : (whi - wlo) * (w * w) + (whi - wlo) * ((w - wlo) * (whi - w)) =
          (whi - wlo) * (w * whi - wlo * whi + wlo * w) := by
        rw [← Int.mul_add, p1]
        have hs : w * w + (w * whi - w * w - wlo * whi + wlo * w) = w * whi - wlo * whi + wlo * w := by omega
        rw [hs]
      rw [p2, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.sub_mul, Int.sub_mul]
      have c1 : whi * (w * whi) = w * (whi * whi) := mul_left_comm whi w whi
      have c2 : whi * (wlo * whi) = wlo * (whi * whi) := mul_left_comm whi wlo whi
      have c3 : whi * (wlo * w) = wlo * (w * whi) := by rw [mul_left_comm whi wlo w, Int.mul_comm whi w]
      have c4 : wlo * (wlo * whi) = whi * (wlo * wlo) := by
        rw [Int.mul_comm wlo whi, mul_left_comm wlo whi wlo]
      have c5 : wlo * (wlo * w) = w * (wlo * wlo) := by
        rw [Int.mul_comm wlo w, mul_left_comm wlo w wlo]
      have c6 : whi * (wlo * w) = wlo * (w * whi) := c3
      have c7 : wlo * (w * whi) = whi * (wlo * w) := c3.symm
      have c8 : w * (wlo * wlo) = wlo * (wlo * w) := c5.symm
      have c9 : whi * (wlo * wlo) = wlo * (wlo * whi) := c4.symm
      have c10 : whi * wlo = wlo * whi := Int.mul_comm whi wlo
      omega
    have hl : (whi - wlo) * w = (whi - w) * wlo + (w - wlo) * whi := by
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.mul_comm w wlo, Int.mul_comm w whi, Int.mul_comm whi wlo]
      omega
    have hid : (whi - wlo) * f w =
        (whi - w) * f wlo + (w - wlo) * f whi + C * (whi - wlo) * ((w - wlo) * (whi - w)) := by
      dsimp only [f]
      rw [expf w, expf wlo, expf whi]
      have h1c : ∀ a b t : Int, (a - b) * (A * B + (A * C - B) * t - C * (t * t) - T) =
          (a - b) * (A * B - T) + (A * C - B) * ((a - b) * t) - C * ((a - b) * (t * t)) := by
        intro a b t
        rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub,
            mul_left_comm (a - b) (A * C - B) t, mul_left_comm (a - b) C (t * t)]
        omega
      rw [h1c whi wlo w, h1c whi w wlo, h1c w wlo whi]
      have h4c : (whi - wlo) * (A * B - T) = (whi - w) * (A * B - T) + (w - wlo) * (A * B - T) := by
        rw [← Int.add_mul]; have : (whi - w) + (w - wlo) = whi - wlo := by omega
        rw [this]
      have h5c : (A * C - B) * ((whi - wlo) * w) =
          (A * C - B) * ((whi - w) * wlo) + (A * C - B) * ((w - wlo) * whi) := by
        rw [hl, Int.mul_add]
      have h6c : C * ((whi - wlo) * (w * w)) + C * (whi - wlo) * ((w - wlo) * (whi - w)) =
          C * ((whi - w) * (wlo * wlo)) + C * ((w - wlo) * (whi * whi)) := by
        rw [Int.mul_assoc C (whi - wlo), ← Int.mul_add, hq, Int.mul_add]
      omega
    have hq_nn : 0 ≤ C * (whi - wlo) * ((w - wlo) * (whi - w)) :=
      Int.mul_nonneg (Int.mul_nonneg hC (by omega)) (Int.mul_nonneg (by omega) (by omega))
    have hfl : 0 < f wlo := by dsimp only [f]; omega
    have hfh : 0 < f whi := by dsimp only [f]; omega
    have hsum_pos : 0 < (whi - w) * f wlo + (w - wlo) * f whi := by
      by_cases hw : w = wlo
      · have hp := Int.mul_pos (by omega : 0 < whi - w) hfl
        have hn := Int.mul_nonneg (by omega : 0 ≤ w - wlo) (by omega : 0 ≤ f whi)
        omega
      · have hp := Int.mul_pos (by omega : 0 < w - wlo) hfh
        have hn := Int.mul_nonneg (by omega : 0 ≤ whi - w) (by omega : 0 ≤ f wlo)
        omega
    have hDf : 0 < (whi - wlo) * f w := by omega
    by_cases hneg : f w ≤ 0
    · have hle : (whi - wlo) * f w ≤ 0 := by
        have := int_mul_le_mul_nonneg_left (by omega : 0 ≤ whi - wlo) hneg
        rw [Int.mul_zero] at this; exact this
      omega
    · dsimp only [f] at hneg; omega
