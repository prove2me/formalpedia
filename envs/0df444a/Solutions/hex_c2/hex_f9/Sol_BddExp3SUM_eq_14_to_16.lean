-- Prove2me | solution 1 for BddExp3SUM.eq_14_to_16
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-28T21:26:15.085249+00:00
-- url     : https://prove2.me/submissions/6879ad4e-5377-48a3-ba4a-6406d605cc90

import Mathlib
import Definitions.hex_43.hex_67.Def_BddExp3SUM_Blocks

namespace Sol_BX

open Real

set_option maxHeartbeats 1000000 in
theorem core (M n R s D N g A G pp p e d c al : ℝ)
    (hn : 16 ≤ n) (hM : 2 ≤ M) (hMR : M ≤ R) (hRn : R ≤ n ^ e) (hnR : n ^ e ≤ 2 * R)
    (he0 : 0 < e) (he : e ≤ 1 / 18) (hc : c = 63 / 1000) (hd : d = e * c / 2)
    (hal : al = 1 / 2 - c / 4)
    (hs1 : 1 ≤ s) (hsa : s ≤ R ^ al) (has : R ^ al ≤ 2 * s)
    (hD1 : 1 ≤ D) (hDR : D ≤ R) (hRD : R / M < D)
    (hp1 : 1 ≤ p) (hpM : p ≤ M)
    (hpp0 : 0 ≤ pp) (hpp1 : D ≤ pp ^ 2) (hpp2 : pp ^ 2 ≤ p * D)
    (hN : N = G * pp) (hG1 : g * n / s ≤ G) (hG2 : G ≤ g * n / s + 1)
    (hA : 0 ≤ A) (hg : M * (A + 1) ≤ g) (hb : M ^ 2 + 1 ≤ g) :
    let K : ℝ := 4 * (g + 1) ^ 2 * M ^ 2
    g * n * √D / s ≤ N ∧ n ≤ g * n * √D / s ∧
      D ≤ R ∧ R ≤ n ^ e ∧ n ^ e ≤ N ^ ((1 : ℝ) / 18) ∧
      D ^ 18 ≤ N ∧ D ^ (1 + c) ≤ N ∧
      (M ^ 2 + 1) * n / s ≤ G ∧
      (⌈A * n ^ 2 / s⌉₊ : ℝ) ≤ (A + 1) * n ^ 2 / s ∧
      g ^ 2 * n ^ 2 * √D / s ^ 2 ≤ N ^ 2 / √D ∧
      g ^ 2 / √M * (n ^ 2 / s) ≤ g ^ 2 * n ^ 2 * √D / s ^ 2 ∧
      (A + 1) * (n ^ 2 / s) ≤ g ^ 2 / √M * (n ^ 2 / s) ∧
      pp ≤ √(p * D) ∧
      G ≤ (g + 1) * n / s ∧
      N ^ 2 / D ^ c ≤ K * (n ^ 2 * R ^ (1 - c) / s ^ 2) ∧
      n ^ 2 * R ^ (1 - c) / s ^ 2 ≤ K * (n ^ 2 * R ^ (-c / 2)) ∧
      N * D ≤ K * (n ^ 2 * R ^ (-c / 2)) ∧
      n * √(p * D) ≤ K * (n ^ 2 * R ^ (-c / 2)) ∧
      n ^ 2 / s ≤ K * (n ^ 2 * R ^ (-c / 2)) ∧
      s ^ 2 * n ^ 2 / R + s ≤ K * (n ^ 2 * R ^ (-c / 2)) ∧
      n ^ 2 * R ^ (-c / 2) ≤ K * n ^ (2 - d) := by
  intro K
  -- basic positivity
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hM0 : 0 < M := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hs0 : 0 < s := by linarith
  have hD0 : 0 < D := by linarith
  have hc0 : 0 < c := by rw [hc]; norm_num
  have hc1 : c < 1 := by rw [hc]; norm_num
  have hg1 : M ≤ g := by nlinarith
  have hg0 : 0 < g := by linarith
  -- R^18 ≤ n
  have hR18 : R ^ 18 ≤ n := by
    calc R ^ 18 ≤ (n ^ e) ^ 18 := pow_le_pow_left₀ hR0.le hRn 18
      _ = n ^ (e * 18) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      _ ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = n := Real.rpow_one n
  have hR3 : R ^ 3 ≤ n := le_trans (pow_le_pow_right₀ hR1 (by norm_num)) hR18
  have hR2 : R ^ 2 ≤ n := le_trans (pow_le_pow_right₀ hR1 (by norm_num)) hR18
  have hRn' : R ≤ n := le_trans (le_self_pow₀ hR1 (by norm_num)) hR18
  have hsR : s ≤ R := by
    refine hsa.trans ?_
    calc R ^ al ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by rw [hal]; linarith)
      _ = R := Real.rpow_one R
  have hsn : s ≤ n := hsR.trans hRn'
  -- a = R^al, b = R^(-c/2)
  set a := R ^ al with ha_def
  set b := R ^ (-c / 2) with hb_def
  have ha0 : 0 < a := Real.rpow_pos_of_pos hR0 _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hR0 _
  have hab : a ^ 2 = R * b := by
    rw [ha_def, hb_def, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le,
      show al * ((2:ℕ):ℝ) = 1 + (-c / 2) by rw [hal]; push_cast; ring, Real.rpow_add hR0, Real.rpow_one]
  have hRb : 1 ≤ R * b := by
    have h := Real.rpow_add hR0 1 (-c / 2)
    rw [Real.rpow_one] at h
    rw [hb_def, ← h]
    exact Real.one_le_rpow hR1 (by linarith)
  have hab1 : 1 ≤ a * b := by
    rw [ha_def, hb_def, ← Real.rpow_add hR0]
    exact Real.one_le_rpow hR1 (by rw [hal]; linarith)
  have hR1c : R ^ (1 - c) = R * b ^ 2 := by
    rw [hb_def, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    have h := Real.rpow_add hR0 1 (-c / 2 * ((2:ℕ):ℝ))
    rw [Real.rpow_one] at h
    rw [← h]; congr 1; push_cast; ring
  have ha2R : a ^ 2 ≤ R := by
    rw [hab]; nlinarith [show b ≤ 1 from Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)]
  have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  -- square roots
  have hsqD : √D ^ 2 = D := Real.sq_sqrt hD0.le
  have hsqD0 : 0 < √D := Real.sqrt_pos.mpr hD0
  have hsqM0 : 0 < √M := Real.sqrt_pos.mpr hM0
  have hsqM : √M ^ 2 = M := Real.sq_sqrt hM0.le
  have hsqMle : √M ≤ M := by
    have := Real.sqrt_le_sqrt (show M ≤ M ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hM0.le] at this
  have hDpp : √D ≤ pp := by
    have := Real.sqrt_le_sqrt hpp1
    rwa [Real.sqrt_sq hpp0] at this
  have hRMD : R ≤ M * D := by
    rw [div_lt_iff₀ hM0] at hRD; linarith
  have hs_sq : s ≤ √M * √D := by
    rw [← Real.sqrt_mul hM0.le]
    have h1 : a ≤ √R := by
      have := Real.sqrt_le_sqrt ha2R
      rwa [Real.sqrt_sq ha0.le] at this
    exact hsa.trans (h1.trans (Real.sqrt_le_sqrt hRMD))
  have hsgD : s ≤ g * √D := by
    calc s ≤ √M * √D := hs_sq
      _ ≤ g * √D := by gcongr; linarith
  -- G, N facts
  have hG0 : 0 ≤ G := le_trans (by positivity) hG1
  have hns : 1 ≤ n / s := (one_le_div hs0).mpr hsn
  have hG3 : G ≤ (g + 1) * n / s := by
    rw [add_mul, add_div, one_mul]; linarith
  have hY : g * n * √D / s = (g * n / s) * √D := by ring
  have hYN : g * n * √D / s ≤ N := by
    rw [hY, hN]; exact mul_le_mul hG1 hDpp hsqD0.le hG0
  have hnY : n ≤ g * n * √D / s := by
    rw [le_div_iff₀ hs0]
    calc n * s ≤ n * (g * √D) := by gcongr
      _ = g * n * √D := by ring
  have hnN : n ≤ N := hnY.trans hYN
  have hN0 : 0 ≤ N := by linarith
  have hppMR : pp ≤ M * R := by
    have : pp ^ 2 ≤ (M * R) ^ 2 := by
      calc pp ^ 2 ≤ p * D := hpp2
        _ ≤ M * R := mul_le_mul hpM hDR hD0.le (by linarith)
        _ ≤ (M * R) ^ 2 := le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hR1) (by norm_num)
    exact (pow_le_pow_iff_left₀ hpp0 (by positivity) (by norm_num)).mp this
  have hpDMR : p * D ≤ M * R := mul_le_mul hpM hDR hD0.le (by linarith)
  -- K facts
  have hu : 1 ≤ (g + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hgu : g + 1 ≤ (g + 1) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hMM : M ≤ M ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hM4 : (2:ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by norm_num) hM 2
  have hKe : K = 4 * ((g + 1) ^ 2 * M ^ 2) := by ring
  have hUM0 : 0 ≤ (g + 1) ^ 2 * M ^ 2 := by positivity
  have hK1 : (g + 1) ^ 2 * M ≤ K := by
    have : (g + 1) ^ 2 * M ≤ (g + 1) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hMM (sq_nonneg _)
    rw [hKe]; linarith
  have hK4 : 4 ≤ K := by
    have : 1 * 2 ^ 2 ≤ (g + 1) ^ 2 * M ^ 2 := mul_le_mul hu hM4 (by norm_num) (by positivity)
    rw [hKe]; linarith
  have hK2 : (g + 1) * M ≤ K := by
    have : (g + 1) * M ≤ (g + 1) ^ 2 * M ^ 2 := mul_le_mul hgu hMM hM0.le (by positivity)
    rw [hKe]; linarith
  have hKM : M ≤ K := by
    have : M ≤ (g + 1) * M := le_mul_of_one_le_left hM0.le (by linarith)
    linarith
  have hnb0 : 0 ≤ n ^ 2 * b := by positivity
  refine ⟨hYN, hnY, hDR, hRn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hG3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- n^e ≤ N^(1/18)
    calc n ^ e ≤ n ^ ((1 : ℝ) / 18) := Real.rpow_le_rpow_of_exponent_le hn1 he
      _ ≤ N ^ ((1 : ℝ) / 18) := Real.rpow_le_rpow hn0.le hnN (by norm_num)
  · calc D ^ 18 ≤ R ^ 18 := pow_le_pow_left₀ hD0.le hDR 18
      _ ≤ N := hR18.trans hnN
  · have h18 : D ^ 18 ≤ N :=
      (pow_le_pow_left₀ hD0.le hDR 18).trans (hR18.trans hnN)
    calc D ^ (1 + c) ≤ D ^ ((18 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by push_cast; linarith)
      _ = D ^ 18 := Real.rpow_natCast D 18
      _ ≤ N := h18
  · refine le_trans ?_ hG1
    gcongr
  · have hx : 0 ≤ A * n ^ 2 / s := by positivity
    have h1 := Nat.ceil_lt_add_one hx
    have h2 : 1 ≤ n ^ 2 / s := by
      rw [one_le_div hs0]; exact hsn.trans (le_self_pow₀ hn1 (by norm_num))
    have : (A + 1) * n ^ 2 / s = A * n ^ 2 / s + n ^ 2 / s := by ring
    rw [this]; linarith
  · -- (14a)
    have hY2 : (g * n * √D / s) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hYN 2
    have : g ^ 2 * n ^ 2 * √D / s ^ 2 = (g * n * √D / s) ^ 2 / √D := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hY2 hsqD0.le
  · -- (14b)
    have hX : 0 ≤ g ^ 2 / √M * (n ^ 2 / s) := by positivity
    have : g ^ 2 * n ^ 2 * √D / s ^ 2 = g ^ 2 / √M * (n ^ 2 / s) * (√M * √D / s) := by
      field_simp
    rw [this]
    exact le_mul_of_one_le_right hX ((one_le_div hs0).mpr hs_sq)
  · -- (14c)
    have hn2s : 0 ≤ n ^ 2 / s := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hn2s
    rw [le_div_iff₀ hsqM0]
    calc (A + 1) * √M ≤ (A + 1) * M := by gcongr
      _ = M * (A + 1) := by ring
      _ ≤ g := hg
      _ ≤ g ^ 2 := by nlinarith
  · have := Real.sqrt_le_sqrt hpp2
    rwa [Real.sqrt_sq hpp0] at this
  · -- (15a)
    have hN2 : N ^ 2 ≤ ((g + 1) * n / s) ^ 2 * (M * D) := by
      rw [hN, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ hG0 hG3 2)
        (hpp2.trans (mul_le_mul_of_nonneg_right hpM hD0.le)) (sq_nonneg _) (sq_nonneg _)
    have hDc0 : 0 < D ^ c := Real.rpow_pos_of_pos hD0 c
    have hDD : D / D ^ c ≤ R ^ (1 - c) := by
      rw [← Real.rpow_one_sub' hD0.le (by linarith)] <;> try linarith
      exact Real.rpow_le_rpow hD0.le hDR (by linarith)
    have hQ : 0 ≤ n ^ 2 * R ^ (1 - c) / s ^ 2 := by positivity
    calc N ^ 2 / D ^ c ≤ ((g + 1) * n / s) ^ 2 * (M * D) / D ^ c :=
          div_le_div_of_nonneg_right hN2 hDc0.le
      _ = ((g + 1) * n / s) ^ 2 * M * (D / D ^ c) := by ring
      _ ≤ ((g + 1) * n / s) ^ 2 * M * R ^ (1 - c) := by gcongr
      _ = (g + 1) ^ 2 * M * (n ^ 2 * R ^ (1 - c) / s ^ 2) := by ring
      _ ≤ K * (n ^ 2 * R ^ (1 - c) / s ^ 2) := mul_le_mul_of_nonneg_right hK1 hQ
  · -- (15b)
    rw [hR1c, div_le_iff₀ (by positivity)]
    have h2s : R * b ≤ 4 * s ^ 2 := by
      rw [← hab]
      calc a ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ ha0.le has 2
        _ = 4 * s ^ 2 := by ring
    calc n ^ 2 * (R * b ^ 2) = n ^ 2 * b * (R * b) := by ring
      _ ≤ n ^ 2 * b * (4 * s ^ 2) := by gcongr
      _ = 4 * (n ^ 2 * b * s ^ 2) := by ring
      _ ≤ K * (n ^ 2 * b * s ^ 2) := by gcongr
      _ = K * (n ^ 2 * b) * s ^ 2 := by ring
  · -- N * D
    have hNle : N ≤ (g + 1) * n * (M * R) := by
      rw [hN]
      have : (g + 1) * n / s ≤ (g + 1) * n := div_le_self (by positivity) hs1
      exact mul_le_mul (hG3.trans this) hppMR hpp0 (by positivity)
    calc N * D ≤ (g + 1) * n * (M * R) * R := mul_le_mul hNle hDR hD0.le (by positivity)
      _ = (g + 1) * M * n * R ^ 2 := by ring
      _ ≤ (g + 1) * M * n * R ^ 2 * (R * b) := le_mul_of_one_le_right (by positivity) hRb
      _ = (g + 1) * M * n * b * R ^ 3 := by ring
      _ ≤ (g + 1) * M * n * b * n := by gcongr
      _ = (g + 1) * M * (n ^ 2 * b) := by ring
      _ ≤ K * (n ^ 2 * b) := mul_le_mul_of_nonneg_right hK2 hnb0
  · -- n √(pD)
    have hsq : √(p * D) ≤ M * R := by
      calc √(p * D) ≤ √((M * R) ^ 2) := Real.sqrt_le_sqrt (hpDMR.trans (by nlinarith))
        _ = M * R := Real.sqrt_sq (by positivity)
    calc n * √(p * D) ≤ n * (M * R) := by gcongr
      _ ≤ n * (M * R) * (R * b) := le_mul_of_one_le_right (by positivity) hRb
      _ = M * n * b * R ^ 2 := by ring
      _ ≤ M * n * b * n := by gcongr
      _ = M * (n ^ 2 * b) := by ring
      _ ≤ K * (n ^ 2 * b) := mul_le_mul_of_nonneg_right hKM hnb0
  · -- n^2/s
    rw [div_le_iff₀ hs0]
    have h1 : 1 ≤ 2 * s * b := by
      have := mul_le_mul_of_nonneg_right has hb0.le
      linarith
    calc n ^ 2 = n ^ 2 * 1 := by ring
      _ ≤ n ^ 2 * (2 * s * b) := by gcongr
      _ = 2 * (n ^ 2 * b * s) := by ring
      _ ≤ K * (n ^ 2 * b * s) := by gcongr; linarith
      _ = K * (n ^ 2 * b) * s := by ring
  · -- (16)
    have h1 : s ^ 2 * n ^ 2 / R ≤ n ^ 2 * b := by
      rw [div_le_iff₀ hR0]
      have : s ^ 2 ≤ R * b := by rw [← hab]; gcongr
      calc s ^ 2 * n ^ 2 ≤ (R * b) * n ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = n ^ 2 * b * R := by ring
    have h2 : s ≤ n ^ 2 * b := by
      calc s ≤ s * (R * b) := le_mul_of_one_le_right hs0.le hRb
        _ = (s * R) * b := by ring
        _ ≤ (R * R) * b := by gcongr
        _ ≤ (n * n) * b := by gcongr
        _ = n ^ 2 * b := by ring
    have : 2 * (n ^ 2 * b) ≤ K * (n ^ 2 * b) := mul_le_mul_of_nonneg_right (by linarith) hnb0
    linarith
  · -- saving
    have hnd0 : 0 < n ^ d := Real.rpow_pos_of_pos hn0 d
    have hnd : n ^ d * b ≤ 2 := by
      have h1 : n ^ d = (n ^ e) ^ (c / 2) := by
        rw [← Real.rpow_mul hn0.le, hd]; ring_nf
      have h2 : (n ^ e) ^ (c / 2) ≤ (2 * R) ^ (c / 2) :=
        Real.rpow_le_rpow (by positivity) hnR (by linarith)
      have h3 : (2 * R) ^ (c / 2) = 2 ^ (c / 2) * R ^ (c / 2) := Real.mul_rpow (by norm_num) hR0.le
      have h4 : R ^ (c / 2) * b = 1 := by
        rw [hb_def, ← Real.rpow_add hR0, show c / 2 + -c / 2 = (0:ℝ) by ring, Real.rpow_zero]
      have h5 : (2:ℝ) ^ (c / 2) ≤ 2 := by
        calc (2:ℝ) ^ (c / 2) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      calc n ^ d * b ≤ (2 ^ (c / 2) * R ^ (c / 2)) * b := by
            rw [h1, ← h3]; gcongr
        _ = 2 ^ (c / 2) * (R ^ (c / 2) * b) := by ring
        _ ≤ 2 := by rw [h4, mul_one]; exact h5
    have h2d : n ^ (2 - d) = n ^ 2 / n ^ d := by
      rw [Real.rpow_sub hn0, Real.rpow_two]
    rw [h2d, mul_div_assoc', le_div_iff₀ hnd0]
    calc n ^ 2 * b * n ^ d = n ^ 2 * (n ^ d * b) := by ring
      _ ≤ n ^ 2 * 2 := by gcongr
      _ = 2 * n ^ 2 := by ring
      _ ≤ K * n ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg n)

end Sol_BX

namespace Sol_BX
open BddExp3SUM

theorem eta_pos (M : ℕ) (hM : 2 ≤ M) : 0 < η M := by
  have h : 0 < C M := Nat.clog_pos (by norm_num) (by omega)
  have h' : (0:ℝ) < C M := by exact_mod_cast h
  unfold η
  exact lt_min (by norm_num) (by positivity)

theorem R_bounds (M n : ℕ) (hM : 2 ≤ M) (hn : 1 ≤ n) :
    (R M n : ℝ) ≤ (n : ℝ) ^ η M ∧ (n : ℝ) ^ η M ≤ 2 * R M n := by
  have hx0 : 0 ≤ η M * Real.logb 2 n :=
    mul_nonneg (eta_pos M hM).le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))
  have hfl : (hExp M n : ℝ) ≤ η M * Real.logb 2 n := Nat.floor_le hx0
  have hlt : η M * Real.logb 2 n < (hExp M n : ℝ) + 1 := Nat.lt_floor_add_one _
  have heq : (2:ℝ) ^ (η M * Real.logb 2 n) = (n:ℝ) ^ η M := by
    rw [mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn)]
  have hR : (R M n : ℝ) = (2:ℝ) ^ (hExp M n : ℝ) := by
    unfold R; push_cast; rw [Real.rpow_natCast]
  constructor
  · rw [hR, ← heq]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
  · rw [hR, ← heq]
    calc (2:ℝ) ^ (η M * Real.logb 2 n) ≤ 2 ^ ((hExp M n : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
      _ = 2 * 2 ^ (hExp M n : ℝ) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring

end Sol_BX

open BddExp3SUM in
theorem solution {M : ℕ} (hM : 2 ≤ M) :
    ∃ C : ℝ, ∀ n p q : ℕ, 16 ≤ n → M ≤ R M n → p.Prime → p ∣ M →
      (R M n : ℝ) / M < (p ^ q : ℕ) → p ^ q ≤ R M n →
      let n' : ℝ := n
      let R' : ℝ := R M n
      let s' : ℝ := σ M n
      let D' : ℝ := (p ^ q : ℕ)
      let N' : ℝ := NN M n p q
      let g : ℝ := g₀ M
      let A' : ℝ := Acoef M
      -- the room and the legality of the call
      g * n' * √D' / s' ≤ N' ∧ n' ≤ g * n' * √D' / s' ∧
      D' ≤ R' ∧ R' ≤ n' ^ η M ∧ n' ^ η M ≤ N' ^ ((1 : ℝ) / 18) ∧
      D' ^ 18 ≤ N' ∧ D' ^ (1 + γ) ≤ N' ∧
      ((M : ℝ) ^ 2 + 1) * n' / s' ≤ (g' M n : ℝ) ∧
      (⌈A' * n' ^ 2 / s'⌉₊ : ℝ) ≤ (A' + 1) * n' ^ 2 / s' ∧
      -- (14)
      g ^ 2 * n' ^ 2 * √D' / s' ^ 2 ≤ N' ^ 2 / √D' ∧
      g ^ 2 / √(M : ℝ) * (n' ^ 2 / s') ≤ g ^ 2 * n' ^ 2 * √D' / s' ^ 2 ∧
      (A' + 1) * (n' ^ 2 / s') ≤ g ^ 2 / √(M : ℝ) * (n' ^ 2 / s') ∧
      -- the two bounds used for the cost
      ((p ^ ((q + 1) / 2) : ℕ) : ℝ) ≤ √(p * D') ∧
      (g' M n : ℝ) ≤ (g + 1) * n' / s' ∧
      -- (15)
      N' ^ 2 / D' ^ γ ≤ C * (n' ^ 2 * R' ^ (1 - γ) / s' ^ 2) ∧
      n' ^ 2 * R' ^ (1 - γ) / s' ^ 2 ≤ C * (n' ^ 2 * R' ^ (-γ / 2)) ∧
      -- the costs covered by (15)
      N' * D' ≤ C * (n' ^ 2 * R' ^ (-γ / 2)) ∧
      n' * √(p * D') ≤ C * (n' ^ 2 * R' ^ (-γ / 2)) ∧
      n' ^ 2 / s' ≤ C * (n' ^ 2 * R' ^ (-γ / 2)) ∧
      -- (16)
      s' ^ 2 * n' ^ 2 / R' + s' ≤ C * (n' ^ 2 * R' ^ (-γ / 2)) ∧
      -- the saving
      n' ^ 2 * R' ^ (-γ / 2) ≤ C * n' ^ (2 - δ M) := by
  refine ⟨4 * ((g₀ M : ℝ) + 1) ^ 2 * (M : ℝ) ^ 2, ?_⟩
  intro n p q hn hMR hp hpM hlo hhi
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hRn, hnR⟩ := Sol_BX.R_bounds M n hM hn1
  have hR2 : (2:ℝ) ≤ R M n := by exact_mod_cast (le_trans hM hMR)
  have hα : (0:ℝ) < α := by unfold α γ; norm_num
  have hRa1 : (1:ℝ) ≤ (R M n : ℝ) ^ α := Real.one_le_rpow (by linarith) hα.le
  have hs1 : 1 ≤ σ M n := Nat.le_floor (by exact_mod_cast hRa1)
  have hsa : (σ M n : ℝ) ≤ (R M n : ℝ) ^ α := Nat.floor_le (by linarith)
  have hsa' : (R M n : ℝ) ^ α < (σ M n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs1' : (1:ℝ) ≤ σ M n := by exact_mod_cast hs1
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpM' : p ≤ M := Nat.le_of_dvd (by omega) hpM
  have hpp1 : p ^ q ≤ (p ^ ((q + 1) / 2)) ^ 2 := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hp1 (by omega)
  have hpp2 : (p ^ ((q + 1) / 2)) ^ 2 ≤ p * p ^ q := by
    rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right hp1 (by omega)
  have hsdef : (σ M n : ℝ) = ((⌊(R M n : ℝ) ^ α⌋₊ : ℕ) : ℝ) := rfl
  have hGdef : g' M n = ⌈(g₀ M * n : ℝ) / σ M n⌉₊ := rfl
  have hG1 : ((g₀ M : ℝ) * n) / σ M n ≤ (g' M n : ℝ) := by rw [hGdef]; exact Nat.le_ceil _
  have hG2 : (g' M n : ℝ) ≤ ((g₀ M : ℝ) * n) / σ M n + 1 := by
    rw [hGdef]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hNdef : (NN M n p q : ℝ) = (g' M n : ℝ) * ((p ^ ((q + 1) / 2) : ℕ) : ℝ) := by
    unfold NN; push_cast; ring
  have hg : (M : ℝ) * ((Acoef M : ℝ) + 1) ≤ (g₀ M : ℝ) := by
    unfold g₀ b₀; push_cast
    have : (0:ℝ) ≤ M := by positivity
    nlinarith
  have hb : (M : ℝ) ^ 2 + 1 ≤ (g₀ M : ℝ) := by
    unfold g₀ b₀; push_cast
    have : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have : (0:ℝ) ≤ Acoef M := by positivity
    nlinarith
  exact Sol_BX.core (M : ℝ) (n : ℝ) (R M n : ℝ) (σ M n : ℝ) ((p ^ q : ℕ) : ℝ) (NN M n p q : ℝ)
    (g₀ M : ℝ) (Acoef M : ℝ) (g' M n : ℝ) ((p ^ ((q + 1) / 2) : ℕ) : ℝ) (p : ℝ) (η M) (δ M) γ α
    (by exact_mod_cast hn) (by exact_mod_cast hM) (by exact_mod_cast hMR) hRn hnR
    (Sol_BX.eta_pos M hM) (min_le_left _ _) rfl rfl rfl
    hs1' hsa (by linarith)
    (by exact_mod_cast Nat.one_le_pow _ _ hp1) (by exact_mod_cast hhi) hlo
    (by exact_mod_cast hp1) (by exact_mod_cast hpM')
    (by positivity) (by exact_mod_cast hpp1) (by exact_mod_cast hpp2)
    hNdef hG1 hG2 (by positivity) hg hb
