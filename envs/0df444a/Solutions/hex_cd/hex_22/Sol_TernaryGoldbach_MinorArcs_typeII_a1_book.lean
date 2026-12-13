-- Prove2me | solution 1 for TernaryGoldbach.MinorArcs.typeII_a1_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T20:10:56.93419+00:00
-- url     : https://prove2.me/submissions/5cb70d2e-870f-4c8b-8c84-016cb89baf28
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_63.hex_05.Def_BookBridgeII
import Definitions.hex_1c.hex_ea.Def_TG29c1
import Definitions.hex_11.hex_82.Def_TG28c
import Definitions.hex_c4.hex_f0.Def_TG28b2
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_3d.hex_61.Def_TG2_Circle
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
import Theorems.hex_4d.hex_4f.Thm_Helfgott_div_totient_lt_book
import Theorems.hex_31.hex_99.Thm_TernaryGoldbach_MinorArcs_typeII_638_book
set_option maxHeartbeats 4000000
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem div_totient_le_large_book {q : ℕ} (hq : (1e6 : ℝ) ≤ q) :
    (q : ℝ) / Nat.totient q ≤ 1.7882 * Real.log (Real.log q) + 0.9549 := by
  have hq1 : 1 ≤ q := by exact_mod_cast (show (1 : ℝ) ≤ q by linarith)
  have h1 := Helfgott.div_totient_lt_book hq1 (by linarith) le_rfl
  have hl : 13.81 ≤ Real.log q := log_1e6_ge.trans (Real.log_le_log (by norm_num) hq)
  have hll : 2.625 ≤ Real.log (Real.log q) := log_1381_ge.trans (Real.log_le_log (by norm_num) hl)
  have hg := exp_gamma_le_sharp
  have h2 : 2.50637 / Real.log (Real.log q) ≤ 0.9549 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : rexp eulerMascheroniConstant * Real.log (Real.log q) ≤
      1.7882 * Real.log (Real.log q) := mul_le_mul_of_nonneg_right hg (by linarith)
  linarith

set_option maxHeartbeats 4000000 in
/-- The main term of `typeII_638` (with `θ = 8`) at the second parameters, for `T/6 < q`,
`16q ≤ x/U`: `≤ √(12 F₀ X₀ B₀) T^{5/2}`. -/
theorem a1_M1_le_book {T : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (hq : T / 6 < q)
    (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    4 * T ^ 3 * √(1 / 4 / (2 * Nat.totient q)) *
      √((Real.log (T ^ 3 / (U2 T * (2 * 8 * q))) + Real.log (2 * q) *
        (Real.log (Real.log (T ^ 3 / U2 T / (2 * q))) -
          Real.log (Real.log (2 * 8 * q / (2 * q))))) *
        (0.15107 * Real.log (T ^ 3 / (U2 T * (2 * 8 * q))) + 0.0231 +
          2 * zeta3 * √(T ^ 3 / (2 * 8 * q)) / U2 T)) ≤
    √(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) * (T ^ 2 * √T) := by
  have hT0 : 0 < T := by linarith
  have hU := U2_ge' hT
  have hU0 : (0 : ℝ) < U2 T := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : 1 ≤ q := by exact_mod_cast (show (1 : ℝ) ≤ q by linarith)
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq1
  set L := Real.log T with hLdef
  have hL := fifteen_six_le_log hT
  -- `u = 6q/T ≥ 1`, `ℓ = log u`.
  set u := 6 * q / T with hudef
  have hu1 : 1 ≤ u := by rw [hudef, le_div_iff₀ hT0]; linarith
  have hu0 : 0 < u := by linarith
  set ℓ := Real.log u with hℓdef
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hu1
  have hexp : rexp ℓ = u := Real.exp_log hu0
  have hqu : (q : ℝ) = T / 6 * u := by rw [hudef]; field_simp
  have hlogq : Real.log q = Real.log (T / 6) + ℓ := by
    rw [hqu, Real.log_mul (by positivity) hu0.ne']
  have hlT6 : Real.log (T / 6) = L - Real.log 6 := Real.log_div hT0.ne' (by norm_num)
  have hlT6' : 13.81 ≤ Real.log (T / 6) :=
    log_1e6_ge.trans (Real.log_le_log (by norm_num) (by linarith))
  have hl6 := log6_ge
  -- `Λ`.
  set Λ := Real.log (T ^ 3 / (U2 T * (2 * 8 * q)))
  have hΛ0 : 0 ≤ Λ := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity), one_mul]
    rw [le_div_iff₀ hU0] at hq16; nlinarith
  have hΛ : Λ ≤ L - 8.09 - ℓ := by
    have h1 : T ^ 3 / (U2 T * (2 * 8 * q)) ≤ T / (3266.64 * u) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hqu]
      have : 3266.64 * T ^ 2 * u ≤ U2 T * (2 * 8 * (T / 6 * u)) := by
        have := mul_le_mul_of_nonneg_right hU (by positivity : (0 : ℝ) ≤ 16 * (T / 6 * u))
        nlinarith
      have hT3 : T ^ 3 = T * T ^ 2 := by ring
      rw [hT3]; nlinarith [mul_le_mul_of_nonneg_left this hT0.le]
    have h2 : Real.log (T / (3266.64 * u)) = L - Real.log 3266.64 - ℓ := by
      rw [Real.log_div hT0.ne' (by positivity), Real.log_mul (by norm_num) hu0.ne']; ring
    have : Λ ≤ Real.log (T / (3266.64 * u)) := Real.log_le_log (by positivity) h1
    linarith [log_3266_ge]
  -- `Φ`.
  have h8 : 2 * 8 * (q : ℝ) / (2 * q) = 8 := by field_simp
  have hl2q : Real.log (2 * q) = L - Real.log 3 + ℓ := by
    have : (2 : ℝ) * q = T / 3 * u := by rw [hqu]; ring
    rw [this, Real.log_mul (by positivity) hu0.ne', Real.log_div hT0.ne' (by norm_num)]
  have hl3 := log3_ge
  have hl2q0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
  have hin8 : 8 ≤ T ^ 3 / U2 T / (2 * q) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hinU : T ^ 3 / U2 T / (2 * q) ≤ T / (408.33 * u) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), hqu]
    have : 408.33 * T ^ 2 * u ≤ U2 T * (2 * (T / 6 * u)) := by
      have := mul_le_mul_of_nonneg_right hU (by positivity : (0 : ℝ) ≤ 2 * (T / 6 * u))
      nlinarith
    have hT3 : T ^ 3 = T * T ^ 2 := by ring
    rw [hT3]; nlinarith [mul_le_mul_of_nonneg_left this hT0.le]
  have hl8 := log8_ge
  have hlin : Real.log (T ^ 3 / U2 T / (2 * q)) ≤ L - 6.0119 := by
    have h1 := Real.log_le_log (by positivity) hinU
    have h2 : Real.log (T / (408.33 * u)) = L - Real.log 408.33 - ℓ := by
      rw [Real.log_div hT0.ne' (by positivity), Real.log_mul (by norm_num) hu0.ne']; ring
    linarith [log_408_ge]
  have hlin0 : 2.0794 ≤ Real.log (T ^ 3 / U2 T / (2 * q)) :=
    hl8.trans (Real.log_le_log (by norm_num) hin8)
  set G := a1G L
  have hGdef : G = Real.log (L - 6.0119) - 0.732 := rfl
  have hll8 := loglog8_ge
  have hbr0 : 0 ≤ Real.log (Real.log (T ^ 3 / U2 T / (2 * q))) - Real.log (Real.log 8) :=
    sub_nonneg.2 (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hin8))
  have hbr : Real.log (Real.log (T ^ 3 / U2 T / (2 * q))) - Real.log (Real.log 8) ≤ G := by
    have := Real.log_le_log (by linarith) hlin
    rw [hGdef]; linarith
  have hG0 : 0 ≤ G := hbr0.trans hbr
  set Φ := Real.log (2 * q) * (Real.log (Real.log (T ^ 3 / U2 T / (2 * q))) -
    Real.log (Real.log (2 * 8 * q / (2 * q))))
  have hΦ0 : 0 ≤ Φ := by simp only [Φ]; rw [h8]; positivity
  have hΦ : Φ ≤ (L - 1.0986 + ℓ) * G := by
    simp only [Φ]; rw [h8]
    exact mul_le_mul (by linarith) hbr hbr0 (by linarith)
  set X0 := a1X0 L
  have hX0def : X0 = (L - 8.09) + (L - 1.0986) * G := rfl
  have hX : Λ + Φ ≤ X0 + G * ℓ := by rw [hX0def]; nlinarith
  have hX0G : 14 * G ≤ X0 := by rw [hX0def]; nlinarith
  -- `B`.
  have hz := zeta3_le
  have hz0 := zeta3_nonneg
  have hBz : 2 * zeta3 * √(T ^ 3 / (2 * 8 * q)) / U2 T ≤ 0.027 := by
    have h1 : √(T ^ 3 / (2 * 8 * q)) ≤ 0.61238 * T := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity), hqu]
      have hT3 : T ^ 3 = T * T ^ 2 := by ring
      rw [hT3]; nlinarith [mul_pos hT0 (mul_pos hT0 hT0), mul_nonneg (mul_nonneg hT0.le
        (mul_nonneg hT0.le hT0.le)) (sub_nonneg.2 hu1)]
    rw [div_le_iff₀ hU0]
    have := mul_le_mul hz h1 (Real.sqrt_nonneg _) (by norm_num)
    nlinarith
  set B := 0.15107 * Λ + 0.0231 + 2 * zeta3 * √(T ^ 3 / (2 * 8 * q)) / U2 T
  set B0 := a1B0 L
  have hB0def : B0 = 0.15107 * (L - 8.09) + 0.0501 := rfl
  have hB0 : 0 ≤ B := by simp only [B]; positivity
  have hB : B ≤ B0 := by simp only [B]; rw [hB0def]; nlinarith
  -- `F`.
  set F0 := a1F0 L
  have hF0def : F0 = 1.7882 * Real.log (L - 1.7917) + 0.9549 := rfl
  have hF := div_totient_le_large_book (q := q) (by linarith)
  have hllq : Real.log (Real.log q) ≤ Real.log (L - 1.7917) + ℓ * 0.07247 := by
    rw [hlogq, hlT6]
    have hpos : 0 < L - Real.log 6 := by linarith
    have h1 : Real.log (L - Real.log 6 + ℓ) = Real.log (L - Real.log 6) +
        Real.log (1 + ℓ / (L - Real.log 6)) := by
      rw [← Real.log_mul hpos.ne' (by positivity)]; congr 1; field_simp
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + ℓ / (L - Real.log 6) by positivity)
    have h3 : ℓ / (L - Real.log 6) ≤ ℓ * 0.07247 := by
      rw [div_le_iff₀ hpos]; nlinarith
    have h4 : Real.log (L - Real.log 6) ≤ Real.log (L - 1.7917) :=
      Real.log_le_log hpos (by linarith)
    rw [h1]; linarith
  have hFle : (q : ℝ) / Nat.totient q ≤ F0 + 0.1296 * ℓ := by rw [hF0def]; nlinarith
  have hF1 : 1 ≤ F0 := by
    rw [hF0def]
    have : 1 ≤ Real.log (L - 1.7917) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    linarith
  -- Assemble.
  have hXB0 : 0 ≤ (Λ + Φ) * B := mul_nonneg (by linarith) hB0
  have hdec := decay_FX hF1 hX0G hG0 hℓ
  rw [hexp] at hdec
  have hkey : 2 * ((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B) / q ≤ 12 * F0 * X0 * B0 / T := by
    have hF00 : 0 ≤ F0 + 0.1296 * ℓ := by linarith
    have hX00 : 0 ≤ X0 + G * ℓ := by nlinarith
    have h1 : ((q : ℝ) / Nat.totient q) * (Λ + Φ) ≤ (F0 + 0.1296 * ℓ) * (X0 + G * ℓ) :=
      mul_le_mul hFle hX (by linarith) hF00
    have h2 : ((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B) ≤ F0 * X0 * u * B0 := by
      calc ((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B) = ((q : ℝ) / Nat.totient q) * (Λ + Φ) * B := by
            ring
        _ ≤ (F0 + 0.1296 * ℓ) * (X0 + G * ℓ) * B0 :=
            mul_le_mul h1 hB (hB0) (mul_nonneg hF00 hX00)
        _ ≤ F0 * X0 * u * B0 := mul_le_mul_of_nonneg_right hdec (by rw [hB0def]; nlinarith)
    rw [div_le_div_iff₀ hq0 hT0]
    have hq6 : 12 * F0 * X0 * B0 * q = 2 * T * (F0 * X0 * u * B0) := by rw [hqu]; ring
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * T)
    nlinarith
  -- `4 x √(1/(8φ)) √(XB) = x √(2 (q/φ) XB / q)`.
  have e1 : 4 * T ^ 3 * √(1 / 4 / (2 * Nat.totient q)) * √((Λ + Φ) * B) =
      T ^ 3 * √(2 * ((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B) / q) := by
    have e0 : 2 * ((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B) / q =
        4 ^ 2 * (1 / 4 / (2 * Nat.totient q)) * ((Λ + Φ) * B) := by
      field_simp; ring
    rw [e0, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 ^ 2 * (1 / 4 / (2 * Nat.totient q)))
      ((Λ + Φ) * B), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 ^ 2) (1 / 4 / (2 * Nat.totient q)),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; ring
  rw [e1]
  have hsT : 0 < √T := Real.sqrt_pos.2 hT0
  calc T ^ 3 * √(2 * ((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B) / q)
      ≤ T ^ 3 * √(12 * F0 * X0 * B0 / T) := by gcongr
    _ = √(12 * F0 * X0 * B0) * (T ^ 2 * √T) := by
        rw [Real.sqrt_div' _ hT0.le]
        have : T ^ 3 = T ^ 2 * √T * √T := by rw [mul_assoc, Real.mul_self_sqrt hT0.le]; ring
        rw [this]; field_simp

theorem a1_M2_le_book {T : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (hq : T / 6 < q)
    (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    4 * √(kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q)) *
      (2 * √(T ^ 3 / U2 T) + √(Real.log (2 * q)) * (2 * rexp 1 * √(2 * q) +
        4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / (2 * q))))) ≤
    4 * √(0.24083 * a1F2 (Real.log T) / 2) * (0.057144 + 0.13418 * √(2 * Real.log T)) *
      (T ^ 2 * √T) := by
  obtain ⟨hqT, hxU, hq6⟩ := a1_facts hT hq hq16
  have hT0 : 0 < T := by linarith
  have hU0 := U2_pos hT
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : 1 ≤ q := by exact_mod_cast (show (1 : ℝ) ≤ q by linarith)
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq1
  set L := Real.log T
  have hL := fifteen_six_le_log hT
  have hκ := kap1_le_second hT
  have hκ0 : 0 ≤ kap1 (T ^ 3) (U2 T) (V2 T) := by unfold kap1; have := zeta3_nonneg; positivity
  -- `q/φ ≤ F₂`.
  have hF := div_totient_le_large_book (q := q) hq6
  have hlq : Real.log q ≤ 2 * L := by
    have : (q : ℝ) ≤ T ^ 2 := by nlinarith [sq_nonneg T]
    have := Real.log_le_log hq0 this
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlq1 : 13.81 ≤ Real.log q := log_1e6_ge.trans (Real.log_le_log (by norm_num) hq6)
  have hF2 : (q : ℝ) / Nat.totient q ≤ a1F2 L := by
    unfold a1F2
    have := Real.log_le_log (by linarith) hlq
    linarith
  have hF20 : 0 ≤ a1F2 L := le_trans (by positivity) hF2
  -- first factor.
  have hA : √(kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q)) ≤
      √(0.24083 * a1F2 L / 2) * (T * √T) := by
    have e : kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q) =
        kap1 (T ^ 3) (U2 T) (V2 T) * ((q : ℝ) / Nat.totient q) / 2 * T ^ 3 := by
      field_simp
    rw [e, Real.sqrt_mul (by positivity)]
    have hT3 : √(T ^ 3) = T * √T := by
      rw [show T ^ 3 = T ^ 2 * T by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hT0.le]
    rw [hT3]
    gcongr
  -- second factor.
  have hin8 : 8 ≤ T ^ 3 / U2 T / (2 * q) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hl8 := log8_ge
  have hlin0 : 2.0794 ≤ Real.log (T ^ 3 / U2 T / (2 * q)) :=
    hl8.trans (Real.log_le_log (by norm_num) hin8)
  have hB1 : 2 * √(T ^ 3 / U2 T) ≤ 0.057144 * T := by
    have : √(T ^ 3 / U2 T) ≤ 0.028572 * T := by
      rw [Real.sqrt_le_left (by positivity)]
      have : T ^ 2 / 1224.99 ≤ (0.028572 * T) ^ 2 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg T]
      linarith
    linarith
  have hB2 : √(Real.log (2 * q)) ≤ √(2 * L) := by
    apply Real.sqrt_le_sqrt
    have : Real.log (2 * q) ≤ Real.log (T ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [sq_nonneg T])
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hB3 : 2 * rexp 1 * √(2 * q) ≤ 0.054918 * T := by
    have h1 : √(2 * q) ≤ 0.0101016 * T := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg T]
    have he := Real.exp_one_lt_d9
    have : 0 ≤ √(2 * (q : ℝ)) := Real.sqrt_nonneg _
    nlinarith
  have hB4 : 4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / (2 * q))) ≤ 0.079256 * T := by
    have : √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / (2 * q))) ≤ 0.019814 * T := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by linarith)]
      have : T ^ 3 / U2 T ≤ (0.019814 * T) ^ 2 * 2.0794 := by
        have : T ^ 2 / 1224.99 ≤ (0.019814 * T) ^ 2 * 2.0794 := by
          rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg T]
        linarith
      nlinarith [sq_nonneg (0.019814 * T)]
    linarith
  have hsum : 2 * √(T ^ 3 / U2 T) + √(Real.log (2 * q)) * (2 * rexp 1 * √(2 * q) +
      4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / (2 * q)))) ≤
      (0.057144 + 0.13418 * √(2 * L)) * T := by
    have h1 : √(Real.log (2 * q)) * (2 * rexp 1 * √(2 * q) +
        4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / (2 * q)))) ≤
        √(2 * L) * (0.134174 * T) :=
      mul_le_mul hB2 (by linarith) (by positivity) (Real.sqrt_nonneg _)
    have : 0 ≤ √(2 * L) * T := by positivity
    nlinarith
  calc 4 * √(kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q)) *
        (2 * √(T ^ 3 / U2 T) + √(Real.log (2 * q)) * (2 * rexp 1 * √(2 * q) +
          4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / (2 * q)))))
      ≤ 4 * (√(0.24083 * a1F2 L / 2) * (T * √T)) * ((0.057144 + 0.13418 * √(2 * L)) * T) := by
        gcongr
    _ = _ := by ring

end TernaryGoldbach.MinorArcs

theorem solution {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : T / 6 < q)
    (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) +
        a1SEC (Real.log T)) * (T ^ 2 * √T) := by
  haveI : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  haveI : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  have hTpos : 0 < T := by linarith
  rw [Bridge.typeII_coe (hx := by positivity)]
  have hT0 : 0 < T := by linarith
  obtain ⟨k, hα⟩ := approx2_abs (by positivity) h
  have hV := V2_le hT0
  have he := Real.exp_one_lt_d9
  have key := typeII_638_book (θ := 8) h.1 h.2.1 hα (by positivity) (one_le_U2 hT) (V2_ge_2e6 hT)
    (Q2_ge hT) (by linarith) (by linarith) (by linarith)
  have h1 := a1_M1_le_book hT hq hq16
  have h2 := a1_M2_le_book hT hq hq16
  have h3 := a1_M3_le hT hq hq16
  have h4 := a1_M4_le hT
  refine key.trans ?_
  have e : (√(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) +
      a1SEC (Real.log T)) * (T ^ 2 * √T) =
      √(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) * (T ^ 2 * √T) +
      4 * √(0.24083 * a1F2 (Real.log T) / 2) * (0.057144 + 0.13418 * √(2 * Real.log T)) *
        (T ^ 2 * √T) +
      4 * (0.49075 * (√6 / 4 * (√1.03 * 2.0795 * √(Real.log T + 0.9809)) +
        0.007143 * (√(2 * Real.log T - 7.1106) * (Real.log T - 6.0119)) +
        1.73207 * (√(Real.log T - 1.0986) + 1 / √(Real.log T - 1.0986)) +
        0.028572 * √(2 * Real.log T - 7.1106))) * (T ^ 2 * √T) +
      8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) * (T ^ 2 * √T) := by
    unfold a1SEC; ring
  rw [e]
  linarith

