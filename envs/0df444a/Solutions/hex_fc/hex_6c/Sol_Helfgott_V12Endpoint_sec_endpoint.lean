-- Prove2me | solution 1 for Helfgott.V12Endpoint.sec_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:21:42.51704+00:00
-- url     : https://prove2.me/submissions/3f4e9e2f-5971-428c-b7f9-712476439be4

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12

open Real
open TernaryGoldbach.MinorArcs

set_option maxHeartbeats 4000000

theorem solution {L a b u₃ rA rB rC rI rD w s : ℝ}
    (ha : 15.6 ≤ a) (haL : a ≤ L) (hLb : L ≤ b)
    (h₃ : Real.log (2 * b) ≤ u₃)
    (hrA : √(b + 0.9809) ≤ rA)
    (hrB : √(2 * b - 7.1106) ≤ rB)
    (hrC : √(b - 1.0986) ≤ rC)
    (hrI₀ : 0 < rI) (hrI : rI ^ 2 ≤ a - 1.0986)
    (hrD : √(2 * b) ≤ rD)
    (hw₀ : 0 ≤ w) (hw : 0.24083 * (1.7882 * u₃ + 0.9549) / 2 ≤ w ^ 2)
    (hs : 4 * (0.49075 * (2.44949 / 4 * (1.01489 * 2.0795 * rA) +
        0.007143 * (rB * (b - 6.0119)) +
        1.73207 * (rC + 1 / rI) + 0.028572 * rB)) +
      8 * 1.4262 * 1.73207 * 0.347013 +
      4 * w * (0.057144 + 0.13418 * rD) ≤ s) :
    a1SEC L ≤ s := by
  have hb : 15.6 ≤ b := ha.trans (haL.trans hLb)
  have hA : √(L + 0.9809) ≤ rA := (Real.sqrt_le_sqrt (by linarith)).trans hrA
  have hB : √(2 * L - 7.1106) ≤ rB := (Real.sqrt_le_sqrt (by linarith)).trans hrB
  have hrB₀ : 0 ≤ rB := (Real.sqrt_nonneg _).trans hB
  have hC : √(L - 1.0986) ≤ rC := (Real.sqrt_le_sqrt (by linarith)).trans hrC
  have hD : √(2 * L) ≤ rD := (Real.sqrt_le_sqrt (by linarith)).trans hrD
  have hIL : rI ≤ √(L - 1.0986) := by
    rw [Real.le_sqrt hrI₀.le (by linarith)]
    exact hrI.trans (by linarith)
  have hI : 1 / √(L - 1.0986) ≤ 1 / rI := one_div_le_one_div_of_le hrI₀ hIL
  have hF₂ : a1F2 L ≤ 1.7882 * u₃ + 0.9549 := by
    unfold a1F2
    have h := Real.log_le_log (by linarith : (0 : ℝ) < 2 * L)
      (show 2 * L ≤ 2 * b by linarith)
    linarith
  have hF₂₀ : 0 ≤ a1F2 L := by
    unfold a1F2
    have h := Real.log_nonneg (show (1 : ℝ) ≤ 2 * L by linarith)
    positivity
  have hW : √(0.24083 * a1F2 L / 2) ≤ w := by
    rw [Real.sqrt_le_left hw₀]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hF₂ (by norm_num)) (by norm_num)).trans hw
  have h6 : √(6 : ℝ) ≤ 2.44949 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h103 : √(1.03 : ℝ) ≤ 1.01489 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hK : √(0.24083 * 0.50001 : ℝ) ≤ 0.347013 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  unfold a1SEC
  have hA'' : √1.03 * 2.0795 * √(L + 0.9809) ≤ 1.01489 * 2.0795 * rA :=
    mul_le_mul (mul_le_mul_of_nonneg_right h103 (by norm_num)) hA
      (Real.sqrt_nonneg _) (by positivity)
  have hA' : √6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) ≤
      2.44949 / 4 * (1.01489 * 2.0795 * rA) :=
    mul_le_mul (div_le_div_of_nonneg_right h6 (by norm_num)) hA''
      (by positivity) (by norm_num)
  have hB'' : √(2 * L - 7.1106) * (L - 6.0119) ≤ rB * (b - 6.0119) :=
    mul_le_mul hB (by linarith) (by linarith) hrB₀
  have hB' : 0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) ≤
      0.007143 * (rB * (b - 6.0119)) := mul_le_mul_of_nonneg_left hB'' (by norm_num)
  have hC' : 1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) ≤
      1.73207 * (rC + 1 / rI) :=
    mul_le_mul_of_nonneg_left (add_le_add hC hI) (by norm_num)
  have hD' : 0.028572 * √(2 * L - 7.1106) ≤ 0.028572 * rB :=
    mul_le_mul_of_nonneg_left hB (by norm_num)
  have hW' : 4 * √(0.24083 * a1F2 L / 2) * (0.057144 + 0.13418 * √(2 * L)) ≤
      4 * w * (0.057144 + 0.13418 * rD) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 4))
      (add_le_add_right
        (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 0.13418)) (0.057144 : ℝ))
      (show (0 : ℝ) ≤ 0.057144 + 0.13418 * √(2 * L) by positivity)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hw₀)
  have hInner := add_le_add (add_le_add (add_le_add hA' hB') hC') hD'
  have hFirst := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hInner (by norm_num : (0 : ℝ) ≤ 0.49075))
    (by norm_num : (0 : ℝ) ≤ 4)
  have hK' := mul_le_mul_of_nonneg_left hK
    (by norm_num : (0 : ℝ) ≤ 8 * 1.4262 * 1.73207)
  exact (add_le_add (add_le_add hFirst hK') hW').trans hs

#print axioms solution
