-- Prove2me | solution 1 for KhintchineTwoRegime.Phi_strict
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T16:04:25.406522+00:00
-- url     : https://prove2.me/submissions/09f0e32b-1d4c-4485-898b-1e94ad4d225b

import Mathlib
import Definitions.hex_d6.hex_11.Def_KhintchineTwoRegime_Phi
import Definitions.hex_7a.hex_78.Def_KhintchineTwoRegime_Abound

open KhintchineTwoRegime

theorem phiStrict_key_ineq (s q x a b c r : ℝ) (hq0 : 99 / 100 ≤ q) (hq1 : q < 1)
    (hx₁ : 0 < x) (hx₂ : x ≤ 1 / 12) (hs0 : 0 < s) (hs1 : s ≤ 1 / 484)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha2 : a ^ 2 = s) (hb2 : b ^ 2 = s + q * x) (hc2 : c ^ 2 = s + q * x - x ^ 2)
    (hr : r < 1415 / 1000) :
    3 * a + 3 * r * x < b + 2 * c := by
  have hab : a ≤ b := by nlinarith
  have hac : a ≤ c := by nlinarith
  have hb3 : b ≤ 3 / 10 := by nlinarith
  have hc3 : c ≤ 3 / 10 := by nlinarith
  have ha3 : a ≤ 1 / 22 := by nlinarith
  have e1 : (b - a) * (b + a) = q * x := by nlinarith
  have e2 : (c - a) * (c + a) = q * x - x ^ 2 := by nlinarith
  have k1 : (99 / 100) * x ≤ (7 / 20) * (b - a) := by nlinarith
  have k2 : (9 / 10) * x ≤ (7 / 20) * (c - a) := by nlinarith
  nlinarith

theorem solution (q x : ℝ)
    (hq₁ : Real.sqrt 483 / 22 ≤ q) (hq₂ : q < 1)
    (hx₁ : 0 < x) (hx₂ : x ≤ 1 / 12) : Abound q < Phi q x := by
  have h483 : (2189 / 100 : ℝ) ≤ Real.sqrt 483 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hq0 : (99 / 100 : ℝ) ≤ q := by linarith
  have hs0 : 0 < 1 - q ^ 2 := by nlinarith
  have hs1 : 1 - q ^ 2 ≤ 1 / 484 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 483 by norm_num)
    have : (Real.sqrt 483 / 22) ^ 2 ≤ q ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq₁ 2
    nlinarith
  have hBpos : 0 ≤ 1 - q ^ 2 + q * x - x ^ 2 := by nlinarith
  have hApos : 0 ≤ 1 - q ^ 2 + q * x := by nlinarith
  have h2 : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2p : 0 < Real.sqrt 2 := by positivity
  have key := phiStrict_key_ineq (1 - q ^ 2) q x (Real.sqrt (1 - q ^ 2)) (Real.sqrt (Aq q x))
    (Real.sqrt (Bq q x)) (Real.sqrt 2) hq0 hq₂ hx₁ hx₂ hs0 hs1
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt hs0.le)
    (by rw [Real.sq_sqrt (by unfold Aq; exact hApos)]; unfold Aq; ring)
    (by rw [Real.sq_sqrt (by unfold Bq; exact hBpos)]; unfold Bq; ring) h2
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold Abound Phi
  have h8 : 0 < 8 * Real.sqrt 2 := by positivity
  have : 3 / (8 * Real.sqrt 2) * Real.sqrt (1 - q ^ 2)
      = 3 * Real.sqrt (1 - q ^ 2) / (8 * Real.sqrt 2) := by ring
  rw [this]
  have hx' : 3 / 8 * x = 3 * Real.sqrt 2 * x / (8 * Real.sqrt 2) := by
    field_simp
  rw [hx']
  have : 3 * Real.sqrt (1 - q ^ 2) / (8 * Real.sqrt 2) + 3 * Real.sqrt 2 * x / (8 * Real.sqrt 2)
      < (Real.sqrt (Aq q x) + 2 * Real.sqrt (Bq q x)) / (8 * Real.sqrt 2) := by
    rw [← add_div]; exact div_lt_div_of_pos_right (by linarith) h8
  linarith
