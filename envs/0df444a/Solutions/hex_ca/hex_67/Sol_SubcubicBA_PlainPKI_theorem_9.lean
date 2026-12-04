-- Prove2me | solution 1 for SubcubicBA.PlainPKI.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:55:19.98773+00:00
-- url     : https://prove2.me/submissions/227317e7-6fdf-4da1-9b23-957b2ea8a46f

import Mathlib
import Definitions.hex_fc.hex_39.Def_SubcubicBA_PlainPKI_Recurrences

/-!
Informal proof. Fix `κ`, write `x = κ n`, `p = pExp`, `p² = 3 - p`.
* Small regime `n ≤ B κ⁴`: `m = n`, `b = 1`, so `f n ≤ 2 f ⌈n/2⌉ + 4 C₀ κ n²`, hence `f n ≤ 36 C₀ κ n²`.
* Large regime: `m = b = M = ⌈c x^{p-1}⌉`, `c x^{p-1} ≤ M ≤ 2 c x^{p-1}`. Every additive term is
  `≤ β x^p`, the `f ⌈n/m⌉` term is `≤ (8 C₀ / c) A x^p (…)`, and `2 (κ⌈n/2⌉)^p ≤ 0.842 x^p`.
* Invariant (strong induction): `f n ≤ A x^p (1 + R κ^10 g n)` with
  `g n = (L₀ / max L₀ (log₂ n))^γ`; `g ⌈n/2⌉ ≤ 1.05 g n` and `g ⌈n/m⌉ ≤ 2^γ g n`.
* Finally `κ ≤ K (log₂ n)^C` and `γ ≥ 10 C` make `R κ^10 g n ≤ R K^10 L₀^γ`.
-/

open SubcubicBA.PlainPKI Real

namespace T9Aux

lemma sqrt13_lo : (3.6:ℝ) < Real.sqrt 13 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt13_hi : Real.sqrt 13 < 3.62 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma p_lo : (1.3:ℝ) < pExp := by unfold pExp; linarith [sqrt13_lo]
lemma p_hi : pExp < 1.31 := by unfold pExp; linarith [sqrt13_hi]

lemma p_sq : pExp * pExp = 3 - pExp := by
  unfold pExp
  have := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  nlinarith

lemma two_rpow_ge : (1.2:ℝ) ≤ (2:ℝ) ^ (0.3:ℝ) := by
  have h10 : ((2:ℝ) ^ (0.3:ℝ)) ^ (10:ℕ) = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  have := pow_lt_pow_left₀ (not_le.mp h) (by positivity) (show (10:ℕ) ≠ 0 by norm_num)
  rw [h10] at this; norm_num at this

lemma two_rpow_le : (2:ℝ) ^ (1 - pExp) ≤ 1 / 1.2 := by
  have h1 : (2:ℝ) ^ (1 - pExp) ≤ (2:ℝ) ^ (-(0.3:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [p_lo])
  rw [Real.rpow_neg (by norm_num)] at h1
  calc (2:ℝ) ^ (1 - pExp) ≤ ((2:ℝ) ^ (0.3:ℝ))⁻¹ := h1
    _ ≤ 1 / 1.2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) two_rpow_ge

lemma K1 (κ N : ℝ) (hκ : 1 ≤ κ) (hN : κ ^ 4 ≤ N) :
    κ ^ 3 * N ≤ (κ * N) ^ (8 - 5 * pExp) := by
  have hp1 := p_lo; have hp2 := p_hi
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hκ0 : 0 < κ := by linarith
  rw [Real.mul_rpow hκ0.le hN0.le]
  have e1 : N ^ (8 - 5 * pExp) = N * N ^ (7 - 5 * pExp) := by
    rw [show (8 - 5 * pExp) = 1 + (7 - 5 * pExp) by ring, Real.rpow_add hN0, Real.rpow_one]
  have e2 : (κ ^ 4) ^ (7 - 5 * pExp) ≤ N ^ (7 - 5 * pExp) :=
    Real.rpow_le_rpow (by positivity) hN (by linarith)
  have e3 : (κ ^ 4) ^ (7 - 5 * pExp) = κ ^ (28 - 20 * pExp) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]; norm_num; ring_nf
  have e4 : κ ^ (3:ℝ) ≤ κ ^ (8 - 5 * pExp) * κ ^ (28 - 20 * pExp) := by
    rw [← Real.rpow_add hκ0]
    exact Real.rpow_le_rpow_of_exponent_le hκ (by linarith)
  rw [e1]
  have : κ ^ 3 = κ ^ (3:ℝ) := by norm_cast
  rw [this]
  calc κ ^ (3:ℝ) * N ≤ κ ^ (8 - 5 * pExp) * κ ^ (28 - 20 * pExp) * N := by gcongr
    _ = κ ^ (8 - 5 * pExp) * (N * (κ ^ 4) ^ (7 - 5 * pExp)) := by rw [e3]; ring
    _ ≤ κ ^ (8 - 5 * pExp) * (N * N ^ (7 - 5 * pExp)) := by gcongr

lemma Mpow_ge (c x M e : ℝ) (hc : 0 < c) (hx : 0 < x) (hM : c * x ^ (pExp - 1) ≤ M)
    (he : 0 ≤ e) : c ^ e * x ^ ((pExp - 1) * e) ≤ M ^ e := by
  have h := Real.rpow_le_rpow (by positivity) hM he
  rwa [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hx.le] at h

lemma K2 (κ N c M : ℝ) (hκ : 1 ≤ κ) (hN : κ ^ 4 ≤ N) (hc : 1 ≤ c)
    (hM : c * (κ * N) ^ (pExp - 1) ≤ M) : (N / M) ^ ((1:ℝ) / 3) * κ ≤ M ^ pExp / c := by
  have hp1 := p_lo; have hp2 := p_hi
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hx : 0 < κ * N := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hc0 : 0 < c := by linarith
  have key : c ^ 3 * (κ ^ 3 * N) ≤ M ^ (3 * pExp + 1) := by
    have h1 := Mpow_ge c (κ * N) M (3 * pExp + 1) hc0 hx hM (by linarith)
    have e : (pExp - 1) * (3 * pExp + 1) = 8 - 5 * pExp := by nlinarith [p_sq]
    rw [e] at h1
    have h2 : c ^ (3:ℝ) ≤ c ^ (3 * pExp + 1) := Real.rpow_le_rpow_of_exponent_le hc (by linarith)
    have h3 : c ^ 3 = c ^ (3:ℝ) := by norm_cast
    rw [h3]
    calc c ^ (3:ℝ) * (κ ^ 3 * N) ≤ c ^ (3 * pExp + 1) * (κ * N) ^ (8 - 5 * pExp) := by
          gcongr
          exact K1 κ N hκ hN
      _ ≤ _ := h1
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by norm_num)]
  rw [mul_pow, div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (M ^ pExp),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hM0.le]
  norm_num
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hM0 (by positivity)]
  have : M ^ (3 * pExp + 1) = M ^ (pExp * 3) * M := by
    rw [Real.rpow_add hM0, Real.rpow_one]; ring_nf
  rw [← this]; nlinarith

lemma part1 (κ N c M : ℝ) (hκ : 1 ≤ κ) (hN : 1 ≤ N) (hc : 1 ≤ c)
    (hM : c * (κ * N) ^ (pExp - 1) ≤ M) : κ * N ≤ M ^ 2 * M ^ pExp / c := by
  have hp1 := p_lo; have hp2 := p_hi
  have hx : 0 < κ * N := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hc0 : 0 < c := by linarith
  have h1 := Mpow_ge c (κ * N) M (pExp + 2) hc0 hx hM (by linarith)
  have e : (pExp - 1) * (pExp + 2) = 1 := by nlinarith [p_sq]
  rw [e, Real.rpow_one, Real.rpow_add hM0] at h1
  have h2 : c ^ (1:ℝ) ≤ c ^ (pExp + 2) := Real.rpow_le_rpow_of_exponent_le hc (by linarith)
  rw [Real.rpow_one] at h2
  rw [le_div_iff₀ hc0, show (M ^ (2:ℝ)) = M ^ 2 by norm_cast] at *
  nlinarith

lemma branch (C₀ κ N c M n' : ℝ) (hC₀ : 0 < C₀) (hκ : 1 ≤ κ) (hN : κ ^ 4 ≤ N) (hc : 1 ≤ c)
    (hM : c * (κ * N) ^ (pExp - 1) ≤ M) (hn'0 : 0 ≤ n') (hn' : n' ≤ 2 * N / M) :
    C₀ * (N / (M * M) + (N / M) ^ ((1:ℝ) / 3)) * κ * (κ * n') ^ pExp ≤
      C₀ * (8 / c) * (κ * N) ^ pExp := by
  have hp1 := p_lo; have hp2 := p_hi
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hN1 : 1 ≤ N := le_trans (one_le_pow₀ hκ) hN
  have hx : 0 < κ * N := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hc0 : 0 < c := by linarith
  have hMp : 0 < M ^ pExp := by positivity
  have hb : (κ * n') ^ pExp ≤ 4 * (κ * N) ^ pExp / M ^ pExp := by
    calc (κ * n') ^ pExp ≤ (2 * (κ * N) / M) ^ pExp := by
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          calc κ * n' ≤ κ * (2 * N / M) := by gcongr
            _ = 2 * (κ * N) / M := by ring
      _ = 2 ^ pExp * (κ * N) ^ pExp / M ^ pExp := by
          rw [Real.div_rpow (by positivity) hM0.le, Real.mul_rpow (by norm_num) hx.le]
      _ ≤ 4 * (κ * N) ^ pExp / M ^ pExp := by
          gcongr
          calc (2:ℝ) ^ pExp ≤ 2 ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := by norm_num
  have h1 := part1 κ N c M hκ hN1 hc hM
  have h2 := K2 κ N c M hκ hN hc hM
  have hX : 0 < (κ * N) ^ pExp := by positivity
  have hs1 : N / (M * M) * κ / M ^ pExp ≤ 1 / c := by
    rw [div_le_div_iff₀ hMp hc0]
    rw [le_div_iff₀ hc0] at h1
    have : N / (M * M) * κ * c = κ * N * c / M ^ 2 := by field_simp
    rw [this, div_le_iff₀ (by positivity)]; nlinarith
  have hs2 : (N / M) ^ ((1:ℝ) / 3) * κ / M ^ pExp ≤ 1 / c := by
    rw [div_le_div_iff₀ hMp hc0]; rw [le_div_iff₀ hc0] at h2; linarith
  have hnn : 0 ≤ C₀ * (N / (M * M) + (N / M) ^ ((1:ℝ) / 3)) * κ := by positivity
  calc C₀ * (N / (M * M) + (N / M) ^ ((1:ℝ) / 3)) * κ * (κ * n') ^ pExp
      ≤ C₀ * (N / (M * M) + (N / M) ^ ((1:ℝ) / 3)) * κ * (4 * (κ * N) ^ pExp / M ^ pExp) := by
        gcongr
    _ = 4 * C₀ * (κ * N) ^ pExp * (N / (M * M) * κ / M ^ pExp +
          (N / M) ^ ((1:ℝ) / 3) * κ / M ^ pExp) := by ring
    _ ≤ 4 * C₀ * (κ * N) ^ pExp * (1 / c + 1 / c) := by gcongr
    _ = C₀ * (8 / c) * (κ * N) ^ pExp := by ring

lemma xcomb (x a b c d : ℝ) (hx : 1 ≤ x) (h : a + b - c ≤ d) :
    x ^ a * x ^ b / x ^ c ≤ x ^ d := by
  have hx0 : 0 < x := by linarith
  rw [← Real.rpow_add hx0, ← Real.rpow_sub hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx h

lemma logb_le_x (N x : ℝ) (hN : 1 ≤ N) (hNx : N ≤ x) :
    Real.logb 2 N ≤ x ^ (4 * pExp - 5) / ((4 * pExp - 5) * Real.log 2) := by
  have hp1 := p_lo
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [← div_div, div_le_div_iff_of_pos_right hl2]
  calc Real.log N ≤ Real.log x := Real.log_le_log (by linarith) hNx
    _ ≤ _ := Real.log_le_rpow_div (by linarith) (by linarith)

noncomputable def beta (c : ℝ) : ℝ := 4 * c + 8 * c ^ 3 + 2 / ((4 * pExp - 5) * Real.log 2)

lemma addit (κ N c M : ℝ) (hκ : 1 ≤ κ) (hN : κ ^ 4 ≤ N) (hc : 1 ≤ c)
    (hM1 : c * (κ * N) ^ (pExp - 1) ≤ M) (hM2 : M ≤ 2 * c * (κ * N) ^ (pExp - 1)) :
    N * M * κ + κ * N * M ^ 2 / M + κ * N ^ ((1:ℝ) / 3) * M ^ 3 / M ^ ((1:ℝ) / 3) +
      κ * N ^ 2 * Real.logb 2 N / (M * M ^ 2) +
      κ * N ^ ((4:ℝ) / 3) * Real.logb 2 N / M ^ ((4:ℝ) / 3) ≤ beta c * (κ * N) ^ pExp := by
  have hp1 := p_lo; have hp2 := p_hi
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hN1 : 1 ≤ N := le_trans (one_le_pow₀ hκ) hN
  set x := κ * N with hxdef
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM1
  have hc0 : 0 < c := by linarith
  have hε : 0 < 4 * pExp - 5 := by linarith
  set ε := 4 * pExp - 5 with hεdef
  have hlog := logb_le_x N x hN1 (by rw [hxdef]; nlinarith)
  have hlog0 : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) hN1
  have hxp1 : x * x ^ (pExp - 1) = x ^ pExp := by
    rw [Real.rpow_sub_one hx0.ne']; field_simp
  -- first two terms
  have hTa : N * M * κ ≤ 2 * c * x ^ pExp := by
    calc N * M * κ = x * M := by rw [hxdef]; ring
      _ ≤ x * (2 * c * x ^ (pExp - 1)) := by gcongr
      _ = 2 * c * x ^ pExp := by rw [← hxp1]; ring
  have hTb : κ * N * M ^ 2 / M ≤ 2 * c * x ^ pExp := by
    have : κ * N * M ^ 2 / M = N * M * κ := by field_simp
    rw [this]; exact hTa
  -- third term, by cubing
  have hTc : κ * N ^ ((1:ℝ) / 3) * M ^ 3 / M ^ ((1:ℝ) / 3) ≤ 8 * c ^ 3 * x ^ pExp := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by norm_num)]
    have e1 : (κ * N ^ ((1:ℝ) / 3) * M ^ 3 / M ^ ((1:ℝ) / 3)) ^ 3 = κ ^ 3 * N * M ^ 8 := by
      rw [div_pow, mul_pow, mul_pow, ← Real.rpow_natCast (N ^ ((1:ℝ) / 3)),
        ← Real.rpow_natCast (M ^ ((1:ℝ) / 3)), ← Real.rpow_mul hN0.le, ← Real.rpow_mul hM0.le]
      norm_num; field_simp
    have e2 : (8 * c ^ 3 * x ^ pExp) ^ 3 = 512 * c ^ 9 * x ^ (3 * pExp) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ pExp), ← Real.rpow_mul hx0.le]; norm_num; ring_nf
    rw [e1, e2]
    have h8 : M ^ 8 ≤ 256 * c ^ 8 * x ^ (8 * pExp - 8) := by
      calc M ^ 8 ≤ (2 * c * x ^ (pExp - 1)) ^ 8 := by gcongr
        _ = 256 * c ^ 8 * x ^ (8 * pExp - 8) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ (pExp - 1)), ← Real.rpow_mul hx0.le]; norm_num
          ring_nf
    have hk := K1 κ N hκ hN
    rw [← hxdef] at hk
    have hcomb : x ^ (8 - 5 * pExp) * x ^ (8 * pExp - 8) = x ^ (3 * pExp) := by
      rw [← Real.rpow_add hx0]; ring_nf
    have hc8 : c ^ 8 ≤ c ^ 9 := pow_le_pow_right₀ hc (by norm_num)
    calc κ ^ 3 * N * M ^ 8 ≤ κ ^ 3 * N * (256 * c ^ 8 * x ^ (8 * pExp - 8)) := by gcongr
      _ ≤ x ^ (8 - 5 * pExp) * (256 * c ^ 8 * x ^ (8 * pExp - 8)) := by gcongr
      _ = 256 * c ^ 8 * x ^ (3 * pExp) := by rw [← hcomb]; ring
      _ ≤ 512 * c ^ 9 * x ^ (3 * pExp) := by
        have : 0 < x ^ (3 * pExp) := by positivity
        have := mul_le_mul_of_nonneg_right hc8 this.le
        have : 0 ≤ c ^ 9 * x ^ (3 * pExp) := by positivity
        nlinarith
  -- log terms
  have hTd : κ * N ^ 2 * Real.logb 2 N / (M * M ^ 2) ≤ x ^ pExp / (ε * Real.log 2) := by
    have hM3 : x ^ (3 * (pExp - 1)) ≤ M * M ^ 2 := by
      have h := Mpow_ge c x M 3 hc0 hx0 hM1 (by norm_num)
      have hc3 : (1:ℝ) ≤ c ^ (3:ℝ) := Real.one_le_rpow hc (by norm_num)
      have h' : M ^ (3:ℝ) = M * M ^ 2 := by
        rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [← h']; rw [mul_comm (pExp - 1) 3] at h
      calc x ^ (3 * (pExp - 1)) ≤ c ^ (3:ℝ) * x ^ (3 * (pExp - 1)) := by
            have : 0 < x ^ (3 * (pExp - 1)) := by positivity
            nlinarith
        _ ≤ _ := h
    have hk2 : κ * N ^ 2 ≤ x ^ (2:ℝ) := by
      rw [show x ^ (2:ℝ) = x ^ 2 by norm_cast, hxdef]; nlinarith
    calc κ * N ^ 2 * Real.logb 2 N / (M * M ^ 2)
        ≤ x ^ (2:ℝ) * (x ^ ε / (ε * Real.log 2)) / x ^ (3 * (pExp - 1)) := by
          gcongr
      _ = (x ^ (2:ℝ) * x ^ ε / x ^ (3 * (pExp - 1))) / (ε * Real.log 2) := by ring
      _ ≤ x ^ pExp / (ε * Real.log 2) := by
          gcongr; exact xcomb x _ _ _ _ hx1 (by rw [hεdef]; linarith)
  have hTe : κ * N ^ ((4:ℝ) / 3) * Real.logb 2 N / M ^ ((4:ℝ) / 3) ≤
      x ^ pExp / (ε * Real.log 2) := by
    have hM4 : x ^ ((pExp - 1) * (4 / 3)) ≤ M ^ ((4:ℝ) / 3) := by
      have h := Mpow_ge c x M (4 / 3) hc0 hx0 hM1 (by norm_num)
      have hc3 : (1:ℝ) ≤ c ^ ((4:ℝ) / 3) := Real.one_le_rpow hc (by norm_num)
      calc x ^ ((pExp - 1) * (4 / 3)) ≤ c ^ ((4:ℝ) / 3) * x ^ ((pExp - 1) * (4 / 3)) := by
            have : 0 < x ^ ((pExp - 1) * (4 / 3)) := by positivity
            nlinarith
        _ ≤ _ := h
    have hk2 : κ * N ^ ((4:ℝ) / 3) ≤ x ^ ((4:ℝ) / 3) := by
      rw [hxdef, Real.mul_rpow (by linarith) hN0.le]
      gcongr
      calc κ = κ ^ (1:ℝ) := (Real.rpow_one κ).symm
        _ ≤ κ ^ ((4:ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hκ (by norm_num)
    calc κ * N ^ ((4:ℝ) / 3) * Real.logb 2 N / M ^ ((4:ℝ) / 3)
        ≤ x ^ ((4:ℝ) / 3) * (x ^ ε / (ε * Real.log 2)) / x ^ ((pExp - 1) * (4 / 3)) := by
          gcongr
      _ = (x ^ ((4:ℝ) / 3) * x ^ ε / x ^ ((pExp - 1) * (4 / 3))) / (ε * Real.log 2) := by ring
      _ ≤ x ^ pExp / (ε * Real.log 2) := by
          gcongr; exact xcomb x _ _ _ _ hx1 (by rw [hεdef]; linarith)
  have hc3 : c ^ 3 * 8 = 8 * c ^ 3 := by ring
  unfold beta
  rw [← hεdef]
  have : 2 / (ε * Real.log 2) * x ^ pExp = x ^ pExp / (ε * Real.log 2) +
      x ^ pExp / (ε * Real.log 2) := by ring
  nlinarith

lemma ceil_half_le (n : ℕ) : (⌈(n:ℝ) / 2⌉₊ : ℝ) ≤ ((n:ℝ) + 1) / 2 := by
  have h1 : ⌈(n:ℝ) / 2⌉₊ ≤ (n + 1) / 2 := by
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
    have : n ≤ (n + 1) / 2 * 2 := by omega
    exact_mod_cast this
  calc (⌈(n:ℝ) / 2⌉₊ : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ (((n + 1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) := Nat.cast_div_le
    _ = ((n:ℝ) + 1) / 2 := by push_cast; ring

lemma ceil_half_lt (n : ℕ) (hn : 2 ≤ n) : ⌈(n:ℝ) / 2⌉₊ < n := by
  have h1 : ⌈(n:ℝ) / 2⌉₊ ≤ n - 1 := by
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
    have : n ≤ (n - 1) * 2 := by omega
    have h2 : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [h2]; have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  omega

lemma half_bound (κ N n₂ : ℝ) (hκ : 1 ≤ κ) (hN : 300 ≤ N) (hn₂0 : 0 ≤ n₂)
    (hn₂ : n₂ ≤ (N + 1) / 2) : 2 * (κ * n₂) ^ pExp ≤ 0.842 * (κ * N) ^ pExp := by
  have hp1 := p_lo; have hp2 := p_hi
  have hN0 : 0 < N := by linarith
  have hx : 0 < κ * N := by positivity
  have hq : 1 ≤ (N + 1) / N := by rw [le_div_iff₀ hN0]; linarith
  have e : κ * ((N + 1) / 2) = (κ * N) * ((N + 1) / N) / 2 := by field_simp
  have hq2 : ((N + 1) / N) ^ pExp ≤ 1.01 := by
    calc ((N + 1) / N) ^ pExp ≤ ((N + 1) / N) ^ (2:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq (by linarith)
      _ = (1 + 1 / N) ^ 2 := by norm_cast; congr 1; field_simp
      _ ≤ 1.01 := by
          have : 1 / N ≤ 1 / 300 := by gcongr
          have : 0 ≤ 1 / N := by positivity
          nlinarith
  have h2 : 2 / (2:ℝ) ^ pExp ≤ 1 / 1.2 := by
    have := two_rpow_le
    rwa [Real.rpow_sub (by norm_num), Real.rpow_one] at this
  have hX : 0 < (κ * N) ^ pExp := by positivity
  calc 2 * (κ * n₂) ^ pExp ≤ 2 * (κ * ((N + 1) / 2)) ^ pExp := by gcongr
    _ = 2 / (2:ℝ) ^ pExp * (((N + 1) / N) ^ pExp * (κ * N) ^ pExp) := by
        rw [e, Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hx.le (by positivity)]
        ring
    _ ≤ 1 / 1.2 * (1.01 * (κ * N) ^ pExp) := by gcongr
    _ ≤ 0.842 * (κ * N) ^ pExp := by nlinarith

noncomputable def gW (L₀ : ℝ) (γ : ℕ) (n : ℕ) : ℝ := (L₀ / max L₀ (Real.logb 2 n)) ^ γ

lemma gW_nonneg (L₀ : ℝ) (γ : ℕ) (n : ℕ) (hL : 0 < L₀) : 0 ≤ gW L₀ γ n := by
  unfold gW
  have : 0 < max L₀ (Real.logb 2 n) := lt_of_lt_of_le hL (le_max_left _ _)
  positivity

lemma gW_le_one (L₀ : ℝ) (γ : ℕ) (n : ℕ) (hL : 0 < L₀) : gW L₀ γ n ≤ 1 := by
  unfold gW
  have : 0 < max L₀ (Real.logb 2 n) := lt_of_lt_of_le hL (le_max_left _ _)
  apply pow_le_one₀ (by positivity)
  rw [div_le_one this]; exact le_max_left _ _

lemma gW_branch (L₀ : ℝ) (γ : ℕ) (n n' : ℕ) (hL : 0 < L₀)
    (h : max L₀ (Real.logb 2 n) / 2 ≤ max L₀ (Real.logb 2 n')) :
    gW L₀ γ n' ≤ 2 ^ γ * gW L₀ γ n := by
  unfold gW
  have h1 : 0 < max L₀ (Real.logb 2 n) := lt_of_lt_of_le hL (le_max_left _ _)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (lt_of_lt_of_le hL (le_max_left _ _))]
  calc L₀ = 2 * (L₀ / max L₀ (Real.logb 2 n)) * (max L₀ (Real.logb 2 n) / 2) := by
        field_simp
    _ ≤ _ := by gcongr

lemma gW_half (L₀ : ℝ) (γ : ℕ) (n n₂ : ℕ) (hγ : 1 ≤ γ) (hL : 25 * (γ:ℝ) ≤ L₀)
    (h : Real.logb 2 n - 1 ≤ Real.logb 2 n₂) : gW L₀ γ n₂ ≤ 1.05 * gW L₀ γ n := by
  unfold gW
  have hγ' : (1:ℝ) ≤ γ := by exact_mod_cast hγ
  have hL0 : 25 ≤ L₀ := by linarith
  set ℓ := max L₀ (Real.logb 2 n) with hℓ
  set ℓ₂ := max L₀ (Real.logb 2 n₂) with hℓ₂
  have hℓL : L₀ ≤ ℓ := le_max_left _ _
  have h2 : ℓ - 1 ≤ ℓ₂ := by
    rw [hℓ, hℓ₂]
    rcases le_total L₀ (Real.logb 2 n) with h3 | h3
    · rw [max_eq_right h3]; exact le_trans h (le_max_right _ _)
    · rw [max_eq_left h3]; linarith [le_max_left L₀ (Real.logb 2 n₂)]
  have hb : 1 - (γ:ℝ) / ℓ ≤ (1 - 1 / ℓ) ^ γ := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1 / ℓ) by
      have : 1 / ℓ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith) γ
    have e : (γ:ℝ) / ℓ = γ * (1 / ℓ) := by ring
    rw [e, ← sub_eq_add_neg] at *; linarith [this]
  have hgl : (γ:ℝ) / ℓ ≤ 1 / 25 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hℓ1 : 0 < ℓ - 1 := by linarith
  have key : (L₀ / (ℓ - 1)) ^ γ * (1 - 1 / ℓ) ^ γ = (L₀ / ℓ) ^ γ := by
    have hℓ0 : ℓ ≠ 0 := by linarith
    rw [← mul_pow]; congr 1; field_simp
  have hA : (L₀ / ℓ₂) ^ γ ≤ (L₀ / (ℓ - 1)) ^ γ := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by linarith) hℓ1 h2
  have hP : 0 ≤ (L₀ / (ℓ - 1)) ^ γ := by positivity
  nlinarith

lemma logb_branch (κ N c M : ℝ) (hκ : 1 ≤ κ) (hN : κ ^ 4 ≤ N) (hc : 1 ≤ c) (hM0 : 0 < M)
    (hM2 : M ≤ 2 * c * (κ * N) ^ (pExp - 1)) (h : 10 * Real.logb 2 (2 * c) ≤ Real.logb 2 N) :
    Real.logb 2 N / 2 ≤ Real.logb 2 (N / M) := by
  have hp1 := p_lo; have hp2 := p_hi
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hN1 : 1 ≤ N := le_trans (one_le_pow₀ hκ) hN
  have hκN : κ ≤ N ^ ((4:ℕ)⁻¹ : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hN (show (0:ℝ) ≤ ((4:ℕ)⁻¹ : ℝ) by positivity)
    rwa [Real.pow_rpow_inv_natCast (by linarith) (by norm_num)] at this
  have hx : (κ * N) ^ (pExp - 1) ≤ N ^ (0.4:ℝ) := by
    calc (κ * N) ^ (pExp - 1) ≤ (N ^ ((4:ℕ)⁻¹ : ℝ) * N) ^ (pExp - 1) := by
          gcongr
          · linarith
      _ = N ^ ((((4:ℕ):ℝ)⁻¹ + 1) * (pExp - 1)) := by
          rw [← Real.rpow_add_one hN0.ne', ← Real.rpow_mul hN0.le]
      _ ≤ N ^ (0.4:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; linarith)
  have hM3 : M ≤ 2 * c * N ^ (0.4:ℝ) := by
    calc M ≤ 2 * c * (κ * N) ^ (pExp - 1) := hM2
      _ ≤ 2 * c * N ^ (0.4:ℝ) := by gcongr
  have hl : Real.logb 2 M ≤ Real.logb 2 (2 * c) + 0.4 * Real.logb 2 N := by
    calc Real.logb 2 M ≤ Real.logb 2 (2 * c * N ^ (0.4:ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hM0 hM3
      _ = _ := by
          rw [Real.logb_mul (by positivity) (by positivity),
            Real.logb_rpow_eq_mul_logb_of_pos hN0]
  rw [Real.logb_div hN0.ne' hM0.ne']
  linarith

lemma small (C₀ B c : ℝ) (κ : ℕ) (f : ℕ → ℝ) (hC₀ : 0 < C₀) (hκ : 1 ≤ κ)
    (hf : BitRecurrence C₀ B c κ f) :
    ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ B * (κ:ℝ) ^ 4 → f n ≤ 36 * C₀ * κ * (n:ℝ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h1 hs
  have hκr : (1:ℝ) ≤ κ := by exact_mod_cast hκ
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : n = 1 := by omega
    subst this; rw [hf.2.2.1]; positivity
  have hr := hf.2.2.2 n hn
  simp only [paramM, paramB, if_pos hs] at hr
  have hN2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (n:ℝ) ≠ 0 := by positivity
  have e1 : (n:ℝ) / n = 1 := div_self hN0
  rw [e1, Nat.ceil_one, hf.2.2.1, mul_zero, add_zero] at hr
  simp only [Nat.cast_one, one_pow, mul_one, one_mul] at hr
  have e2 : (κ:ℝ) * n / n = κ := by field_simp
  have e3 : (κ:ℝ) * (n:ℝ) ^ ((1:ℝ) / 3) / (n:ℝ) ^ ((1:ℝ) / 3) = κ := by
    have : (n:ℝ) ^ ((1:ℝ) / 3) ≠ 0 := by positivity
    field_simp
  have e4 : (κ:ℝ) * (n:ℝ) ^ 2 * Real.logb 2 n / (n:ℝ) ^ 2 = κ * Real.logb 2 n := by
    field_simp
  have e5 : (κ:ℝ) * (n:ℝ) ^ ((4:ℝ) / 3) * Real.logb 2 n / (n:ℝ) ^ ((4:ℝ) / 3) =
      κ * Real.logb 2 n := by
    have : (n:ℝ) ^ ((4:ℝ) / 3) ≠ 0 := by positivity
    field_simp
  rw [e2, e3, e4, e5] at hr
  have hL : Real.logb 2 n ≤ 2 * n := by
    unfold Real.logb
    have hl2 : (1/2:ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    rw [div_le_iff₀ (by linarith)]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < n by positivity)
    nlinarith
  have hL0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by linarith)
  set n₂ := ⌈(n:ℝ) / 2⌉₊ with hn₂
  have hn₂lt := ceil_half_lt n hn
  have hn₂le := ceil_half_le n
  have hn₂1 : 1 ≤ n₂ := by
    rw [hn₂, Nat.one_le_ceil_iff]; positivity
  have hih := ih n₂ hn₂lt hn₂1 (le_trans (by exact_mod_cast hn₂lt.le) hs)
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have : n = 2 := by omega
    subst this
    have : n₂ = 1 := by rw [hn₂]; norm_num
    rw [this, hf.2.2.1] at hr
    norm_num at hr ⊢
    nlinarith
  have hN3 : (3:ℝ) ≤ n := by exact_mod_cast h3
  have hsq : (n₂:ℝ) ^ 2 ≤ (((n:ℝ) + 1) / 2) ^ 2 := by
    gcongr
  have hC : 0 ≤ C₀ * (κ:ℝ) := by positivity
  have key : 2 * (36 * C₀ * κ * (((n:ℝ) + 1) / 2) ^ 2) +
      C₀ * (n * n * κ + κ + κ + κ * Real.logb 2 n + κ * Real.logb 2 n) ≤
      36 * C₀ * κ * (n:ℝ) ^ 2 := by
    have : C₀ * (n * n * κ + κ + κ + κ * Real.logb 2 n + κ * Real.logb 2 n) ≤
        C₀ * κ * (n * n + 2 + 4 * n) := by nlinarith
    have hq : 18 * (((n:ℝ) + 1)) ^ 2 + (n * n + 2 + 4 * n) ≤ 36 * (n:ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hq hC
    nlinarith
  nlinarith

lemma logb_le_x' (y ε : ℝ) (hy : 1 ≤ y) (hε : 0 < ε) :
    Real.logb 2 y ≤ y ^ ε / (ε * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [← div_div, div_le_div_iff_of_pos_right hl2]
  exact Real.log_le_rpow_div (by linarith) hε

noncomputable def dd (γ : ℕ) : ℝ := 2 + 4 * γ / (6 * Real.log 2)

noncomputable def Rr (C₀ B : ℝ) (γ : ℕ) : ℝ := 36 * C₀ * B * dd γ ^ γ

lemma weight_ge (B L₀ : ℝ) (γ κ n : ℕ) (hB : 1 ≤ B) (hγ : 1 ≤ γ) (hL1 : 1 ≤ L₀)
    (hLB : Real.logb 2 B ≤ L₀) (hκ : 1 ≤ κ) (hn : 1 ≤ n) (hs : (n:ℝ) ≤ B * (κ:ℝ) ^ 4) :
    1 ≤ dd γ ^ γ * (κ:ℝ) ^ 6 * gW L₀ γ n := by
  have hκr : (1:ℝ) ≤ κ := by exact_mod_cast hκ
  have hγr : (1:ℝ) ≤ γ := by exact_mod_cast hγ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  set ε : ℝ := 6 / γ with hε
  have hε0 : 0 < ε := by positivity
  set ℓ := max L₀ (Real.logb 2 n) with hℓ
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlogκ : Real.logb 2 κ ≤ κ ^ ε / (ε * Real.log 2) := logb_le_x' κ ε hκr hε0
  have hlκ0 : 0 ≤ Real.logb 2 κ := Real.logb_nonneg (by norm_num) hκr
  have hln : Real.logb 2 n ≤ Real.logb 2 B + 4 * Real.logb 2 κ := by
    calc Real.logb 2 n ≤ Real.logb 2 (B * (κ:ℝ) ^ 4) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hs
      _ = _ := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]; push_cast; ring
  have hℓle : ℓ ≤ L₀ * (2 + 4 * Real.logb 2 κ) := by
    apply max_le <;> nlinarith
  have hke : (1:ℝ) ≤ (κ:ℝ) ^ ε := Real.one_le_rpow hκr hε0.le
  have hdk : 2 + 4 * Real.logb 2 κ ≤ dd γ * (κ:ℝ) ^ ε := by
    unfold dd
    have e : 4 * (γ:ℝ) / (6 * Real.log 2) = 4 / (ε * Real.log 2) := by
      rw [hε]; field_simp
    rw [e]
    have : 4 * Real.logb 2 κ ≤ 4 / (ε * Real.log 2) * (κ:ℝ) ^ ε := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith
    nlinarith
  have h6 : (κ:ℝ) ^ 6 = ((κ:ℝ) ^ ε) ^ γ := by
    rw [← Real.rpow_mul_natCast (by positivity), hε, div_mul_cancel₀ _ (by positivity)]
    norm_cast
  unfold gW
  rw [h6, ← hℓ, ← mul_pow, ← mul_pow]
  apply one_le_pow₀
  rw [mul_div_assoc', le_div_iff₀ hℓ0, one_mul]
  have hL0 : 0 ≤ L₀ := by linarith
  calc ℓ ≤ L₀ * (2 + 4 * Real.logb 2 κ) := hℓle
    _ ≤ L₀ * (dd γ * (κ:ℝ) ^ ε) := by gcongr
    _ = _ := by ring

lemma main (C₀ B c L₀ : ℝ) (γ κ : ℕ) (f : ℕ → ℝ) (hC₀ : 0 < C₀) (hB : 300 ≤ B) (hγ : 1 ≤ γ)
    (hc : 200 * C₀ * 2 ^ γ + 2 ≤ c) (hL25 : 25 * (γ:ℝ) ≤ L₀)
    (hLc : 5 * Real.logb 2 (2 * c) ≤ L₀) (hLB : Real.logb 2 B ≤ L₀) (hL1 : 1 ≤ L₀)
    (hκ : 1 ≤ κ) (hf : BitRecurrence C₀ B c κ f) :
    ∀ n : ℕ, 1 ≤ n → f n ≤ (1 + 20 * C₀ * beta c) * ((κ:ℝ) * n) ^ pExp *
      (1 + Rr C₀ B γ * (κ:ℝ) ^ 10 * gW L₀ γ n) := by
  have hp1 := p_lo; have hp2 := p_hi
  have hκr : (1:ℝ) ≤ κ := by exact_mod_cast hκ
  have hc1 : 1 ≤ c := by have : 0 ≤ 200 * C₀ * 2 ^ γ := by positivity
                         linarith
  have hc0 : 0 < c := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 ≤ beta c := by
    unfold beta; have : 0 < 4 * pExp - 5 := by linarith
    positivity
  set A := 1 + 20 * C₀ * beta c with hA
  have hA1 : 1 ≤ A := by have : 0 ≤ 20 * C₀ * beta c := by positivity
                         linarith
  have hR : 0 ≤ Rr C₀ B γ := by
    unfold Rr dd; positivity
  set V := Rr C₀ B γ * (κ:ℝ) ^ 10 with hV
  have hV0 : 0 ≤ V := by positivity
  have hL0 : 0 < L₀ := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h1
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast h1
  set x : ℝ := (κ:ℝ) * n with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact one_le_mul_of_one_le_of_one_le hκr hnr
  have hX : 0 ≤ x ^ pExp := by positivity
  have hg0 := gW_nonneg L₀ γ n hL0
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : n = 1 := by omega
    subst this; rw [hf.2.2.1]; positivity
  by_cases hs : (n:ℝ) ≤ B * (κ:ℝ) ^ 4
  · -- small regime
    have h1' := small C₀ B c κ f hC₀ hκ hf n h1 hs
    have hw := weight_ge B L₀ γ κ n (by linarith) hγ hL1 hLB hκ h1 hs
    have hxp : x ≤ x ^ pExp := by
      calc x = x ^ (1:ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ pExp := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hk : (κ:ℝ) * (n:ℝ) ^ 2 ≤ B * (κ:ℝ) ^ 4 * x ^ pExp := by
      calc (κ:ℝ) * (n:ℝ) ^ 2 = x * n := by rw [hx]; ring
        _ ≤ x ^ pExp * (B * (κ:ℝ) ^ 4) := by gcongr
        _ = _ := by ring
    have hBk : 0 ≤ 36 * C₀ * B * (κ:ℝ) ^ 4 * x ^ pExp := by
      have : (0:ℝ) ≤ B := by linarith
      positivity
    calc f n ≤ 36 * C₀ * κ * (n:ℝ) ^ 2 := h1'
      _ = 36 * C₀ * ((κ:ℝ) * (n:ℝ) ^ 2) := by ring
      _ ≤ 36 * C₀ * (B * (κ:ℝ) ^ 4 * x ^ pExp) := by gcongr
      _ = 36 * C₀ * B * (κ:ℝ) ^ 4 * x ^ pExp * 1 := by ring
      _ ≤ 36 * C₀ * B * (κ:ℝ) ^ 4 * x ^ pExp * (dd γ ^ γ * (κ:ℝ) ^ 6 * gW L₀ γ n) := by
          gcongr
      _ = x ^ pExp * (V * gW L₀ γ n) := by rw [hV]; unfold Rr; ring
      _ ≤ A * x ^ pExp * (1 + V * gW L₀ γ n) := by
          have h0 : 0 ≤ x ^ pExp * (V * gW L₀ γ n) := by positivity
          have h1 := mul_le_mul_of_nonneg_right hA1 (show 0 ≤ x ^ pExp * (1 + V * gW L₀ γ n) by positivity)
          linarith only [h0, h1, hX]
  · -- large regime
    push Not at hs
    have hr := hf.2.2.2 n hn
    simp only [paramM, paramB, if_neg (not_le.mpr hs)] at hr
    rw [← hx] at hr
    set Mn : ℕ := ⌈c * x ^ (pExp - 1)⌉₊ with hMn
    set M : ℝ := (Mn : ℝ) with hMdef
    set N : ℝ := (n : ℝ) with hN
    have hκ4 : (κ:ℝ) ^ 4 ≤ N := by
      have : (κ:ℝ) ^ 4 ≤ B * (κ:ℝ) ^ 4 := le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    have hN300 : 300 ≤ N := by
      have : B ≤ B * (κ:ℝ) ^ 4 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hκr)
      linarith
    have hxe : 1 ≤ x ^ (pExp - 1) := Real.one_le_rpow hx1 (by linarith)
    have hM1 : c * x ^ (pExp - 1) ≤ M := Nat.le_ceil _
    have hM2 : M ≤ 2 * c * x ^ (pExp - 1) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ c * x ^ (pExp - 1) by positivity)
      have : 1 ≤ c * x ^ (pExp - 1) := one_le_mul_of_one_le_of_one_le hc1 hxe
      rw [hMdef]; linarith
    have hM2r : (2:ℝ) ≤ M := by
      have : c ≤ c * x ^ (pExp - 1) := le_mul_of_one_le_right hc0.le hxe
      have : (0:ℝ) ≤ 200 * C₀ * 2 ^ γ := by positivity
      linarith
    have hM0 : 0 < M := by linarith
    have hMn2 : 2 ≤ Mn := by
      have : ((2:ℕ):ℝ) ≤ (Mn:ℝ) := by rw [← hMdef]; exact_mod_cast hM2r
      exact_mod_cast this
    -- the halving term
    set n₂ := ⌈N / 2⌉₊ with hn₂
    have hn₂lt : n₂ < n := ceil_half_lt n hn
    have hn₂le : (n₂:ℝ) ≤ (N + 1) / 2 := ceil_half_le n
    have hn₂1 : 1 ≤ n₂ := by rw [hn₂, Nat.one_le_ceil_iff]; positivity
    have hn₂ge : N / 2 ≤ (n₂:ℝ) := Nat.le_ceil _
    have hlog₂ : Real.logb 2 N - 1 ≤ Real.logb 2 n₂ := by
      calc Real.logb 2 N - 1 = Real.logb 2 (N / 2) := by
            rw [Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)]
        _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by positivity) hn₂ge
    have hih₂ := ih n₂ hn₂lt hn₂1
    have hg₂ := gW_half L₀ γ n n₂ hγ hL25 hlog₂
    have hhalf := half_bound κ N n₂ hκr hN300 (by positivity) hn₂le
    have hY₂ : 0 ≤ ((κ:ℝ) * n₂) ^ pExp := by positivity
    have hT1 : 2 * f n₂ ≤ 0.842 * A * x ^ pExp * (1 + 1.05 * (V * gW L₀ γ n)) := by
      have hg2' : V * gW L₀ γ n₂ ≤ 1.05 * (V * gW L₀ γ n) := by
        have := mul_le_mul_of_nonneg_left hg₂ hV0; linarith
      calc 2 * f n₂ ≤ 2 * (A * ((κ:ℝ) * n₂) ^ pExp * (1 + V * gW L₀ γ n₂)) := by linarith
        _ = A * (2 * ((κ:ℝ) * n₂) ^ pExp) * (1 + V * gW L₀ γ n₂) := by ring
        _ ≤ A * (0.842 * x ^ pExp) * (1 + 1.05 * (V * gW L₀ γ n)) := by
            gcongr
            · have := gW_nonneg L₀ γ n₂ hL0; positivity
        _ = _ := by ring
    -- additive terms
    have hT2 := addit κ N c M hκr hκ4 hc1 hM1 hM2
    -- the branch term
    set G := V * gW L₀ γ n with hG
    have hG0 : 0 ≤ G := by positivity
    set T := C₀ * (8 / c) with hT
    have hTγ : T * 2 ^ γ ≤ 0.04 := by
      rw [hT]
      have h2γ : (0:ℝ) < 2 ^ γ := by positivity
      rw [show C₀ * (8 / c) * 2 ^ γ = 8 * (C₀ * 2 ^ γ) / c by ring, div_le_iff₀ hc0]
      linarith
    have hTle : T ≤ 0.04 := by
      have : (1:ℝ) ≤ 2 ^ γ := one_le_pow₀ (by norm_num)
      have : 0 ≤ T := by positivity
      have := le_mul_of_one_le_right this ‹(1:ℝ) ≤ 2 ^ γ›
      linarith
    set n' := ⌈N / M⌉₊ with hn'
    have hcoef : 0 ≤ C₀ * (N / (M * M) + (N / M) ^ ((1:ℝ) / 3)) * κ := by positivity
    have hT3 : C₀ * (N / (M * M) + (N / M) ^ ((1:ℝ) / 3)) * κ * f n' ≤
        A * x ^ pExp * (T + T * 2 ^ γ * G) := by
      rcases Nat.lt_or_ge n' 2 with h' | h'
      · have hn'1 : n' = 1 := by
          have : 0 < n' := by rw [hn', Nat.ceil_pos]; positivity
          omega
        rw [hn'1, hf.2.2.1, mul_zero]; positivity
      have hNM : 1 < N / M := by
        have := (Nat.lt_ceil (n := 1)).mp (by rw [← hn']; omega)
        exact_mod_cast this
      have hn'le : (n':ℝ) ≤ 2 * N / M := by
        have e1 := Nat.ceil_lt_add_one (show 0 ≤ N / M by positivity)
        rw [← hn'] at e1
        have e2 : 2 * N / M = N / M + N / M := by ring
        linarith only [e1, e2, hNM]
      have hn'lt : n' < n := by
        have : n' ≤ n₂ := Nat.ceil_mono (div_le_div_of_nonneg_left (by positivity) (by norm_num) hM2r)
        omega
      have hih' := ih n' hn'lt (le_trans (by norm_num) h')
      have hg' : gW L₀ γ n' ≤ 2 ^ γ * gW L₀ γ n := by
        apply gW_branch L₀ γ n n' hL0
        rw [← hN]
        rcases le_or_gt (Real.logb 2 N) (2 * L₀) with hl | hl
        · calc max L₀ (Real.logb 2 N) / 2 ≤ L₀ := by
                rw [div_le_iff₀ (by norm_num)]
                apply max_le <;> linarith
            _ ≤ _ := le_max_left _ _
        · have hb := logb_branch κ N c M hκr hκ4 hc1 hM0 hM2 (by linarith)
          have hb2 : Real.logb 2 (N / M) ≤ Real.logb 2 n' :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (Nat.le_ceil _)
          rw [max_eq_right (by linarith : L₀ ≤ Real.logb 2 N)]
          exact le_trans (le_trans hb hb2) (le_max_right _ _)
      have hbr := branch C₀ κ N c M n' hC₀ hκr hκ4 hc1 hM1 (by positivity) hn'le
      rw [← hx] at hbr
      have hVg : 1 + V * gW L₀ γ n' ≤ 1 + 2 ^ γ * G := by
        have h := mul_le_mul_of_nonneg_left hg' hV0
        have e : V * (2 ^ γ * gW L₀ γ n) = 2 ^ γ * G := by rw [hG]; ring
        linarith only [h, e]
      have hY' : 0 ≤ ((κ:ℝ) * n') ^ pExp := by positivity
      calc C₀ * (N / (M * M) + (N / M) ^ ((1:ℝ) / 3)) * κ * f n'
          ≤ C₀ * (N / (M * M) + (N / M) ^ ((1:ℝ) / 3)) * κ *
              (A * ((κ:ℝ) * n') ^ pExp * (1 + 2 ^ γ * G)) := by
            gcongr
            exact le_trans hih' (by gcongr)
        _ = A * (1 + 2 ^ γ * G) *
              (C₀ * (N / (M * M) + (N / M) ^ ((1:ℝ) / 3)) * κ * ((κ:ℝ) * n') ^ pExp) := by ring
        _ ≤ A * (1 + 2 ^ γ * G) * (T * x ^ pExp) := by
            gcongr
        _ = A * x ^ pExp * (T + T * 2 ^ γ * G) := by ring
    -- combine
    have hCβ : C₀ * beta c ≤ 0.05 * A := by rw [hA]; linarith
    have hAX : 0 ≤ A * x ^ pExp := by positivity
    have hsum : C₀ * (N * M * κ + κ * N * M ^ 2 / M + κ * N ^ ((1:ℝ) / 3) * M ^ 3 / M ^ ((1:ℝ) / 3) +
        κ * N ^ 2 * Real.logb 2 N / (M * M ^ 2) +
        κ * N ^ ((4:ℝ) / 3) * Real.logb 2 N / M ^ ((4:ℝ) / 3)) ≤ 0.05 * A * x ^ pExp := by
      calc _ ≤ C₀ * (beta c * x ^ pExp) := by gcongr
        _ = (C₀ * beta c) * x ^ pExp := by ring
        _ ≤ (0.05 * A) * x ^ pExp := by gcongr
    have hfin : f n ≤ 0.842 * A * x ^ pExp * (1 + 1.05 * G) + 0.05 * A * x ^ pExp +
        A * x ^ pExp * (T + T * 2 ^ γ * G) := by linarith
    have h3 : A * x ^ pExp * (T * 2 ^ γ * G) ≤ A * x ^ pExp * (0.04 * G) := by
      gcongr
    have h4 : A * x ^ pExp * T ≤ A * x ^ pExp * 0.04 := by gcongr
    have h5 : 0 ≤ A * x ^ pExp * G := by positivity
    calc f n ≤ _ := hfin
      _ ≤ A * x ^ pExp * (1 + G) := by linarith only [h3, h4, h5, hAX]

lemma final_w (K C L₀ : ℝ) (γ κ n : ℕ) (hK : 0 < K) (hC : 0 < C) (hL1 : 1 ≤ L₀)
    (hγ : 10 * C ≤ γ) (hn : 1 ≤ n) (hκn : (κ:ℝ) ≤ K * Real.logb 2 n ^ C) :
    (κ:ℝ) ^ 10 * gW L₀ γ n ≤ K ^ 10 * L₀ ^ γ := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  set l := Real.logb 2 (n:ℝ) with hl
  have hl0 : 0 ≤ l := Real.logb_nonneg (by norm_num) hnr
  set μ := max L₀ l with hμ
  have hμ1 : 1 ≤ μ := le_trans hL1 (le_max_left _ _)
  have hμ0 : 0 < μ := by linarith
  have h1 : (κ:ℝ) ^ 10 ≤ K ^ 10 * μ ^ γ := by
    have h2 : l ^ C ≤ μ ^ C := Real.rpow_le_rpow hl0 (le_max_right _ _) hC.le
    have h3 : (μ ^ C) ^ 10 ≤ μ ^ γ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμ0.le, ← Real.rpow_natCast μ γ]
      exact Real.rpow_le_rpow_of_exponent_le hμ1 (by push_cast; linarith)
    calc (κ:ℝ) ^ 10 ≤ (K * l ^ C) ^ 10 := by gcongr
      _ ≤ (K * μ ^ C) ^ 10 := by gcongr
      _ = K ^ 10 * (μ ^ C) ^ 10 := by ring
      _ ≤ K ^ 10 * μ ^ γ := by gcongr
  unfold gW
  rw [← hl, ← hμ]
  have hg : 0 ≤ (L₀ / μ) ^ γ := by have : 0 ≤ L₀ := by linarith
                                   positivity
  calc (κ:ℝ) ^ 10 * (L₀ / μ) ^ γ ≤ K ^ 10 * μ ^ γ * (L₀ / μ) ^ γ := by gcongr
    _ = K ^ 10 * L₀ ^ γ := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hμ0.ne']

end T9Aux

open T9Aux in
theorem solution (K C C₀ : ℝ) (hK : 0 < K) (hC : 0 < C) (hC₀ : 0 < C₀) :
    ∃ B₀ c₀ : ℝ, 0 < B₀ ∧ 0 < c₀ ∧ ∀ B c : ℝ, B₀ ≤ B → c₀ ≤ c → ∃ A : ℝ, 0 < A ∧
      ∀ (κ : ℕ) (f : ℕ → ℝ), 1 ≤ κ → SubcubicBA.PlainPKI.BitRecurrence C₀ B c κ f →
        ∀ n : ℕ, 1 ≤ n → (κ : ℝ) ≤ K * Real.logb 2 n ^ C →
          f n ≤ A * ((κ : ℝ) * n) ^ SubcubicBA.PlainPKI.pExp := by
  set γ : ℕ := ⌈10 * C⌉₊ + 1 with hγdef
  have hγ1 : 1 ≤ γ := by omega
  have hγC : 10 * C ≤ γ := by
    rw [hγdef]; push_cast; linarith [Nat.le_ceil (10 * C)]
  refine ⟨300, 200 * C₀ * 2 ^ γ + 2, by norm_num, by positivity, ?_⟩
  intro B c hB hc
  set L₀ : ℝ := 25 * γ + 5 * |Real.logb 2 (2 * c)| + |Real.logb 2 B| + 1 with hL₀
  have hβ : 0 ≤ beta c := by
    unfold beta; have : 0 < 4 * pExp - 5 := by linarith [p_lo]
    have hc0 : 0 ≤ c := by have : (0:ℝ) ≤ 200 * C₀ * 2 ^ γ := by positivity
                           linarith
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    positivity
  have hR : 0 ≤ Rr C₀ B γ := by
    unfold Rr dd
    have : (0:ℝ) ≤ B := by linarith
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    positivity
  have hL1 : 1 ≤ L₀ := by
    rw [hL₀]; have : (0:ℝ) ≤ γ := by positivity
    linarith [abs_nonneg (Real.logb 2 (2 * c)), abs_nonneg (Real.logb 2 B)]
  refine ⟨(1 + 20 * C₀ * beta c) * (1 + Rr C₀ B γ * K ^ 10 * L₀ ^ γ), by positivity, ?_⟩
  intro κ f hκ hf n hn hκn
  have hm := main C₀ B c L₀ γ κ f hC₀ hB hγ1 hc
    (by rw [hL₀]; linarith [abs_nonneg (Real.logb 2 (2 * c)), abs_nonneg (Real.logb 2 B)])
    (by rw [hL₀]; have : (0:ℝ) ≤ γ := by positivity
        linarith [le_abs_self (Real.logb 2 (2 * c)), abs_nonneg (Real.logb 2 B)])
    (by rw [hL₀]; have : (0:ℝ) ≤ γ := by positivity
        linarith [le_abs_self (Real.logb 2 B), abs_nonneg (Real.logb 2 (2 * c))])
    hL1 hκ hf n hn
  have hw := final_w K C L₀ γ κ n hK hC hL1 hγC hn hκn
  have hX : 0 ≤ ((κ:ℝ) * n) ^ pExp := by positivity
  have hA0 : 0 ≤ 1 + 20 * C₀ * beta c := by positivity
  calc f n ≤ (1 + 20 * C₀ * beta c) * ((κ:ℝ) * n) ^ pExp *
        (1 + Rr C₀ B γ * (κ:ℝ) ^ 10 * gW L₀ γ n) := hm
    _ ≤ (1 + 20 * C₀ * beta c) * ((κ:ℝ) * n) ^ pExp * (1 + Rr C₀ B γ * K ^ 10 * L₀ ^ γ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := mul_le_mul_of_nonneg_left hw hR
        rw [← mul_assoc, ← mul_assoc] at h
        linarith
    _ = _ := by ring
