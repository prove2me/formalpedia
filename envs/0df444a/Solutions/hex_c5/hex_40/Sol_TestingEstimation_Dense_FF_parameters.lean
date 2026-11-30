-- Prove2me | solution 1 for TestingEstimation.Dense.FF.parameters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:50.540235+00:00
-- url     : https://prove2.me/submissions/87538351-d5f7-4495-a767-a7e8123d937b

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

noncomputable section
open TestingEstimation.Dense

namespace G5P

theorem one_le_pow' {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : 1 ≤ x ^ n := one_le_pow₀ hx

theorem pow_mono' {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (h : a ≤ b) : x ^ a ≤ x ^ b :=
  pow_le_pow_right₀ hx h

theorem sizeA (k u L : ℝ) (hk : 2 ≤ k) (hu : 1 ≤ u) (hL : 2 ≤ L) :
    2 * k ^ 2 * u ≤ 1000 * (k ^ 12 * u ^ 6 * L ^ 2) := by
  have hk1 : 1 ≤ k := by linarith
  have h1 : k ^ 2 ≤ k ^ 12 := pow_mono' hk1 (by norm_num)
  have h2 : u ≤ u ^ 6 := by simpa using pow_mono' hu (show 1 ≤ 6 by norm_num)
  have h3 : (1:ℝ) ≤ L ^ 2 := one_le_pow' (by linarith) 2
  calc 2 * k ^ 2 * u = 2 * (k ^ 2 * u * 1) := by ring
    _ ≤ 1000 * (k ^ 12 * u ^ 6 * L ^ 2) := by gcongr; norm_num

theorem Zbound (Q k u L N : ℝ) (hQ : 1 ≤ Q) (hk : 2 ≤ k) (hu : 1 ≤ u) (hL : 0 ≤ L)
    (hN : N ≤ 2000 * (k ^ 12 * u ^ 6 * L ^ 2)) :
    2 * N * Q * u ≤ (Q * k ^ 2 * u) ^ 13 * L ^ 2 := by
  have hk1 : 1 ≤ k := by linarith
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  have hZ4 : 4 ≤ Q * k ^ 2 * u := by
    calc (4:ℝ) = 1 * 4 * 1 := by norm_num
      _ ≤ Q * k ^ 2 * u := by gcongr
  have hZ6 : 4096 ≤ (Q * k ^ 2 * u) ^ 6 := by
    calc (4096:ℝ) = 4 ^ 6 := by norm_num
      _ ≤ _ := by gcongr
  have hZ7 : Q * k ^ 12 * u ^ 7 ≤ (Q * k ^ 2 * u) ^ 7 := by
    rw [mul_pow, mul_pow, ← pow_mul]
    have h1 : Q ≤ Q ^ 7 := by simpa using pow_mono' hQ (show 1 ≤ 7 by norm_num)
    have h2 : k ^ 12 ≤ k ^ (2 * 7) := pow_mono' hk1 (by norm_num)
    gcongr
  have hNQ : 2 * N * Q * u ≤ 4000 * (Q * k ^ 12 * u ^ 7) * L ^ 2 := by
    have : 0 ≤ Q * u := by positivity
    calc 2 * N * Q * u = 2 * N * (Q * u) := by ring
      _ ≤ 2 * (2000 * (k ^ 12 * u ^ 6 * L ^ 2)) * (Q * u) := by gcongr
      _ = 4000 * (Q * k ^ 12 * u ^ 7) * L ^ 2 := by ring
  calc 2 * N * Q * u ≤ 4000 * (Q * k ^ 12 * u ^ 7) * L ^ 2 := hNQ
    _ ≤ (Q * k ^ 2 * u) ^ 6 * (Q * k ^ 2 * u) ^ 7 * L ^ 2 := by gcongr; linarith
    _ = (Q * k ^ 2 * u) ^ 13 * L ^ 2 := by ring

theorem expoA (k u L lq lu : ℝ) (hk : 2 ≤ k) (hu : 1 ≤ u) (hL : 2 ≤ L)
    (hlq0 : 0 ≤ lq) (hlq : lq ≤ L) (hlu : lu ≤ L) (Tσ : ℝ)
    (hTσ : Tσ ≤ (2 * k ^ 2 * u) * (45 * k ^ 4 * u ^ 2 * L)) :
    Tσ * lq + lu ≤ 2 * (1000 * (k ^ 12 * u ^ 6 * L ^ 2)) * u ^ (-2:ℤ) / k ^ 2 := by
  have hk1 : 1 ≤ k := by linarith
  have hkpos : 0 < k := by linarith
  have hupos : 0 < u := by linarith
  have e1 : 2 * (1000 * (k ^ 12 * u ^ 6 * L ^ 2)) * u ^ (-2:ℤ) / k ^ 2 =
      2000 * (k ^ 10 * u ^ 4 * L ^ 2) := by
    rw [zpow_neg, zpow_ofNat]
    field_simp
    ring
  rw [e1]
  have hA : Tσ * lq ≤ 90 * (k ^ 6 * u ^ 3 * L ^ 2) := by
    by_cases hT0 : Tσ ≤ 0
    · have : Tσ * lq ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hT0 hlq0
      have : 0 ≤ 90 * (k ^ 6 * u ^ 3 * L ^ 2) := by positivity
      linarith
    · push Not at hT0
      calc Tσ * lq ≤ ((2 * k ^ 2 * u) * (45 * k ^ 4 * u ^ 2 * L)) * L := by
            gcongr
        _ = 90 * (k ^ 6 * u ^ 3 * L ^ 2) := by ring
  have hB : lu ≤ k ^ 6 * u ^ 3 * L ^ 2 := by
    have h1 : 1 ≤ k ^ 6 * u ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow' hk1 6) (one_le_pow' hu 3)
    have h2 : L ≤ L ^ 2 := by nlinarith
    have h3 : L ^ 2 ≤ k ^ 6 * u ^ 3 * L ^ 2 := by
      have : 0 ≤ L ^ 2 := by positivity
      nlinarith
    linarith
  have hC : 91 * (k ^ 6 * u ^ 3 * L ^ 2) ≤ 2000 * (k ^ 10 * u ^ 4 * L ^ 2) := by
    have h1 : 1 ≤ k ^ 4 * u := one_le_mul_of_one_le_of_one_le (one_le_pow' hk1 4) hu
    have h0 : 0 ≤ k ^ 6 * u ^ 3 * L ^ 2 := by positivity
    have : k ^ 10 * u ^ 4 * L ^ 2 = (k ^ 6 * u ^ 3 * L ^ 2) * (k ^ 4 * u) := by ring
    rw [this]
    nlinarith
  linarith

theorem sizeG (k u L : ℝ) (hk : 2 ≤ k) (hu : 1 ≤ u) (hL : 2 ≤ L) :
    k * (2 * k ^ 2 * u) * (45 * k ^ 4 * u ^ 2 * L) ≤ u⁻¹ * (1000 * (k ^ 12 * u ^ 6 * L ^ 2)) := by
  have hk1 : 1 ≤ k := by linarith
  have hupos : 0 < u := by linarith
  have e : u⁻¹ * (1000 * (k ^ 12 * u ^ 6 * L ^ 2)) = (90 * (k ^ 7 * u ^ 3 * L)) * ((1000/90) * (k ^ 5 * u ^ 2 * L)) := by
    field_simp
  rw [e]
  have h0 : 0 ≤ 90 * (k ^ 7 * u ^ 3 * L) := by positivity
  have h1 : 1 ≤ (1000/90) * (k ^ 5 * u ^ 2 * L) := by
    have : 1 ≤ k ^ 5 * u ^ 2 * L :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow' hk1 5) (one_le_pow' hu 2)) (by linarith)
    nlinarith
  calc k * (2 * k ^ 2 * u) * (45 * k ^ 4 * u ^ 2 * L) = 90 * (k ^ 7 * u ^ 3 * L) := by ring
    _ ≤ _ := le_mul_of_one_le_right h0 h1

end G5P

open G5P

set_option maxHeartbeats 1000000 in
theorem solution : ∃ c : ℝ, 1 ≤ c ∧ ∀ k : ℕ, 2 ≤ k → ∀ Q : ℕ, 1 ≤ Q →
    ∀ θ : ℝ, 0 < θ → θ < 1 →
    let L : ℝ := logTwo ((Q:ℝ) * (k:ℝ) ^ 2 / θ)
    let N : ℕ := ⌈c * (k:ℝ) ^ 12 * (θ ^ 6)⁻¹ * L ^ 2⌉₊
    ∃ T σ : ℕ, 2 ≤ T ∧ T ≤ N ∧ 1 ≤ σ ∧
      (k:ℝ) ^ 2 / T ≤ θ ∧
      2 * k * (θ / k + (k:ℝ) ^ 2 / σ) ≤ 4 * θ ∧
      2 * N * (Q:ℝ) * Real.exp (-2 * (θ / k) ^ 2 * σ / (k:ℝ) ^ 2) ≤ θ ∧
      2 * (k:ℝ) ^ 2 / N ≤ θ ∧
      (Q:ℝ) ^ (T * σ) * Real.exp (-2 * θ ^ 2 * N / (k:ℝ) ^ 2) ≤ θ ∧
      (k:ℝ) * T * σ / N ≤ θ ∧
      (k:ℝ) ^ 2 / N ≤ θ ∧
      ∀ n : ℝ, c ^ 2 * (k:ℝ) ^ 24 * (θ ^ 13)⁻¹ * L ^ 4 ≤ n → (N:ℝ) ^ 2 / n ≤ 4 * θ := by
  refine ⟨1000, by norm_num, ?_⟩
  intro k hk Q hQ θ hθ hθ1 L N
  have hK : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hK1 : (1:ℝ) ≤ k := by linarith
  have hKpos : (0:ℝ) < k := by linarith
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hqpos : (0:ℝ) < Q := by linarith
  set u : ℝ := θ⁻¹ with hu
  have hu1 : 1 ≤ u := by rw [hu]; exact one_le_inv₀ hθ |>.2 hθ1.le
  have hupos : 0 < u := by linarith
  have hθu : θ = u⁻¹ := by rw [hu, inv_inv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith

  have hZ : (Q:ℝ) * (k:ℝ) ^ 2 / θ = Q * k ^ 2 * u := by rw [hu, div_eq_mul_inv]
  have hZ4 : 4 ≤ (Q:ℝ) * k ^ 2 * u := by
    have : 4 ≤ (k:ℝ) ^ 2 := by nlinarith
    have : 1 * 4 * 1 ≤ (Q:ℝ) * k ^ 2 * u := by gcongr
    linarith
  have hLdef : L = Real.log (Q * k ^ 2 * u) / Real.log 2 := by
    show logTwo _ = _; unfold logTwo; rw [hZ]
  have hlZ0 : 0 ≤ Real.log (Q * k ^ 2 * u) := Real.log_nonneg (by linarith)
  have hLlog : Real.log (Q * k ^ 2 * u) ≤ L := by
    rw [hLdef, le_div_iff₀ hlog2]; nlinarith
  have hL2 : 2 ≤ L := by
    rw [hLdef, le_div_iff₀ hlog2]
    have : Real.log 4 ≤ Real.log (Q * k ^ 2 * u) := Real.log_le_log (by norm_num) hZ4
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlogQ : Real.log Q ≤ L := by
    have : Real.log Q ≤ Real.log (Q * k ^ 2 * u) := by
      apply Real.log_le_log hqpos
      have : 1 ≤ (k:ℝ) ^ 2 * u := one_le_mul_of_one_le_of_one_le (one_le_pow' hK1 2) hu1
      nlinarith
    linarith
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hq
  have hlogu : Real.log u ≤ L := by
    have : Real.log u ≤ Real.log (Q * k ^ 2 * u) := by
      apply Real.log_le_log hupos
      have : 1 ≤ (Q:ℝ) * k ^ 2 := one_le_mul_of_one_le_of_one_le hq (one_le_pow' hK1 2)
      nlinarith
    linarith

  set P : ℝ := k ^ 12 * u ^ 6 * L ^ 2 with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow' hK1 12) (one_le_pow' hu1 6)) (one_le_pow' (by linarith) 2)
  have hNdef : N = ⌈1000 * (k:ℝ) ^ 12 * (θ ^ 6)⁻¹ * L ^ 2⌉₊ := rfl
  have hinner : 1000 * (k:ℝ) ^ 12 * (θ ^ 6)⁻¹ * L ^ 2 = 1000 * P := by
    rw [hP, hθu, inv_pow, inv_inv]; ring
  have hN1 : 1000 * P ≤ (N:ℝ) := by rw [hNdef, ← hinner]; exact Nat.le_ceil _
  have hN2 : (N:ℝ) ≤ 2000 * P := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1000 * (k:ℝ) ^ 12 * (θ ^ 6)⁻¹ * L ^ 2 by positivity)
    rw [← hNdef, hinner] at this
    linarith
  have hNpos : (0:ℝ) < N := by linarith

  set ℓ : ℝ := Real.log (2 * N * Q / θ) with hℓ
  have hℓarg : 2 * (N:ℝ) * Q / θ = 2 * N * Q * u := by rw [hu, div_eq_mul_inv]
  have hℓpos' : 0 < 2 * (N:ℝ) * Q * u := by positivity
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, hℓarg, Real.le_log_iff_exp_le hℓpos']
    have := Real.exp_one_lt_d9
    have : 2000 ≤ 2 * (N:ℝ) * Q * u := by
      have h1 : 2000 ≤ 2 * (N:ℝ) := by linarith
      have h2 : 1 ≤ (Q:ℝ) * u := one_le_mul_of_one_le_of_one_le hq hu1
      nlinarith
    linarith
  have hℓL : ℓ ≤ 15 * L := by
    rw [hℓ, hℓarg]
    have hb := Zbound Q k u L N hq hK hu1 (by linarith) hN2
    have hL0 : 0 < L := by linarith
    have h1 : Real.log (2 * N * Q * u) ≤ Real.log ((Q * k ^ 2 * u) ^ 13 * L ^ 2) :=
      Real.log_le_log hℓpos' hb
    have h3 : Real.log ((Q * k ^ 2 * u) ^ 13 * L ^ 2) = 13 * Real.log (Q * k ^ 2 * u) + 2 * Real.log L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
    have h2 : Real.log L ≤ L := by have := Real.log_le_sub_one_of_pos hL0; linarith
    linarith only [h1, h3, h2, hLlog]

  refine ⟨⌈(k:ℝ) ^ 2 / θ⌉₊, ⌈(k:ℝ) ^ 3 / θ + (k:ℝ) ^ 4 * (θ ^ 2)⁻¹ * ℓ⌉₊, ?_⟩
  set T : ℕ := ⌈(k:ℝ) ^ 2 / θ⌉₊ with hT
  set σ : ℕ := ⌈(k:ℝ) ^ 3 / θ + (k:ℝ) ^ 4 * (θ ^ 2)⁻¹ * ℓ⌉₊ with hσ
  have hTin : (k:ℝ) ^ 2 / θ = k ^ 2 * u := by rw [hu, div_eq_mul_inv]
  have hσin : (k:ℝ) ^ 3 / θ + (k:ℝ) ^ 4 * (θ ^ 2)⁻¹ * ℓ = k ^ 3 * u + k ^ 4 * u ^ 2 * ℓ := by
    rw [hu, div_eq_mul_inv, inv_pow]
  have hT1 : (k:ℝ) ^ 2 * u ≤ T := by rw [hT, ← hTin]; exact Nat.le_ceil _
  have hT2 : (T:ℝ) ≤ 2 * k ^ 2 * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (k:ℝ) ^ 2 / θ by positivity)
    rw [← hT, hTin] at this
    have : 1 ≤ (k:ℝ) ^ 2 * u := one_le_mul_of_one_le_of_one_le (one_le_pow' hK1 2) hu1
    linarith
  have hσ1 : (k:ℝ) ^ 3 * u + k ^ 4 * u ^ 2 * ℓ ≤ σ := by rw [hσ, ← hσin]; exact Nat.le_ceil _
  have hσ2 : (σ:ℝ) ≤ 45 * k ^ 4 * u ^ 2 * L := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ (k:ℝ) ^ 3 / θ + (k:ℝ) ^ 4 * (θ ^ 2)⁻¹ * ℓ by positivity)
    rw [← hσ, hσin] at hceil
    have hA : 1 ≤ (k:ℝ) ^ 4 * u ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow' hK1 4) (one_le_pow' hu1 2)
    have hB : (k:ℝ) ^ 3 * u ≤ k ^ 4 * u ^ 2 * ℓ := by
      have : (k:ℝ) ^ 3 * u ≤ k ^ 4 * u ^ 2 := by
        have e : (k:ℝ) ^ 4 * u ^ 2 = (k ^ 3 * u) * (k * u) := by ring
        rw [e]
        exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hK1 hu1)
      calc _ ≤ (k:ℝ) ^ 4 * u ^ 2 := this
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hℓ1
    have hC : 1 ≤ (k:ℝ) ^ 4 * u ^ 2 * ℓ := one_le_mul_of_one_le_of_one_le hA hℓ1
    have hD : (k:ℝ) ^ 4 * u ^ 2 * ℓ ≤ k ^ 4 * u ^ 2 * (15 * L) := by gcongr
    have hE : (k:ℝ) ^ 4 * u ^ 2 * (15 * L) * 3 = 45 * k ^ 4 * u ^ 2 * L := by ring
    linarith only [hceil, hB, hC, hD, hE]
  have hσpos : (0:ℝ) < σ := by
    have : (0:ℝ) < (k:ℝ) ^ 3 * u + k ^ 4 * u ^ 2 * ℓ := by positivity
    linarith
  have hTpos : (0:ℝ) < T := by have : (0:ℝ) < k ^ 2 * u := by positivity
                               linarith
  have hsA := sizeA k u L hK hu1 hL2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have : (4:ℝ) ≤ k ^ 2 * u := by
      have : (4:ℝ) ≤ k ^ 2 := by nlinarith
      nlinarith
    have : (2:ℝ) ≤ T := by linarith
    exact_mod_cast this
  ·
    have : (T:ℝ) ≤ N := by linarith
    exact_mod_cast this
  · exact_mod_cast hσpos
  · rw [div_le_iff₀ hTpos, hθu]
    rw [inv_mul_eq_div, le_div_iff₀ hupos]
    linarith
  · have h1 : (k:ℝ) ^ 2 / σ ≤ θ / k := by
      rw [div_le_div_iff₀ hσpos hKpos, hθu]
      have : (k:ℝ) ^ 3 * u ≤ σ := by nlinarith [show 0 ≤ (k:ℝ) ^ 4 * u ^ 2 * ℓ by positivity]
      have e : u⁻¹ * (σ:ℝ) = σ / u := by ring
      rw [e, le_div_iff₀ hupos]; nlinarith
    have e : 2 * (k:ℝ) * (θ / k) = 2 * θ := by field_simp
    have : 2 * (k:ℝ) * (θ / k + (k:ℝ) ^ 2 / σ) ≤ 2 * k * (θ / k + θ / k) := by gcongr
    linarith
  ·
    have hE : ℓ ≤ 2 * (θ / k) ^ 2 * σ / (k:ℝ) ^ 2 := by
      have e : 2 * (θ / (k:ℝ)) ^ 2 * σ / (k:ℝ) ^ 2 = 2 * (σ / (k ^ 4 * u ^ 2)) := by
        rw [hθu]; field_simp
      rw [e]
      have : k ^ 4 * u ^ 2 * ℓ ≤ (σ:ℝ) := by nlinarith [show 0 ≤ (k:ℝ) ^ 3 * u by positivity]
      have h : ℓ ≤ σ / (k ^ 4 * u ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hexp : Real.exp (-2 * (θ / k) ^ 2 * σ / (k:ℝ) ^ 2) ≤ Real.exp (-ℓ) := by
      apply Real.exp_le_exp.2
      have e : -2 * (θ / (k:ℝ)) ^ 2 * σ / (k:ℝ) ^ 2 = -(2 * (θ / k) ^ 2 * σ / (k:ℝ) ^ 2) := by ring
      rw [e]; linarith
    have hel : Real.exp (-ℓ) = θ / (2 * N * Q) := by
      rw [Real.exp_neg, hℓ, Real.exp_log (by positivity)]
      field_simp
    calc 2 * (N:ℝ) * Q * Real.exp (-2 * (θ / k) ^ 2 * σ / (k:ℝ) ^ 2)
        ≤ 2 * N * Q * Real.exp (-ℓ) := by gcongr
      _ = θ := by rw [hel]; field_simp
  · rw [div_le_iff₀ hNpos, hθu, inv_mul_eq_div, le_div_iff₀ hupos]
    linarith
  ·
    have hQe : (Q:ℝ) ^ (T * σ) = Real.exp (((T * σ : ℕ) : ℝ) * Real.log Q) := by
      rw [Real.exp_nat_mul, Real.exp_log hqpos]
    rw [hQe, ← Real.exp_add]
    have hθe : θ = Real.exp (-Real.log u) := by
      rw [Real.exp_neg, Real.exp_log hupos, hθu]
    conv_rhs => rw [hθe]
    apply Real.exp_le_exp.2
    have hTσ : ((T * σ : ℕ) : ℝ) ≤ (2 * k ^ 2 * u) * (45 * k ^ 4 * u ^ 2 * L) := by
      push_cast; gcongr
    have hx := expoA k u L (Real.log Q) (Real.log u) hK hu1 hL2 hlogQ0 hlogQ hlogu _ hTσ
    have hNθ : 2 * (1000 * (k ^ 12 * u ^ 6 * L ^ 2)) * u ^ (-2:ℤ) / k ^ 2 ≤ 2 * θ ^ 2 * N / (k:ℝ) ^ 2 := by
      have e : (u⁻¹) ^ 2 = u ^ (-2:ℤ) := by rw [zpow_neg, zpow_ofNat, inv_pow]
      calc 2 * (1000 * (k ^ 12 * u ^ 6 * L ^ 2)) * u ^ (-2:ℤ) / k ^ 2
          ≤ 2 * (N:ℝ) * u ^ (-2:ℤ) / k ^ 2 := by gcongr
        _ = 2 * θ ^ 2 * N / (k:ℝ) ^ 2 := by rw [hθu, e]; ring
    have e : -2 * θ ^ 2 * (N:ℝ) / (k:ℝ) ^ 2 = -(2 * θ ^ 2 * N / (k:ℝ) ^ 2) := by ring
    rw [e]
    linarith
  ·
    rw [div_le_iff₀ hNpos, hθu]
    have hg := sizeG k u L hK hu1 hL2
    have : (k:ℝ) * T * σ ≤ k * (2 * k ^ 2 * u) * (45 * k ^ 4 * u ^ 2 * L) := by gcongr
    have : u⁻¹ * (1000 * (k ^ 12 * u ^ 6 * L ^ 2)) ≤ u⁻¹ * N := by gcongr
    linarith
  · rw [div_le_iff₀ hNpos, hθu, inv_mul_eq_div, le_div_iff₀ hupos]
    nlinarith [show (0:ℝ) ≤ k ^ 2 * u by positivity]
  · intro n hn
    have hthr : 1000 ^ 2 * (k:ℝ) ^ 24 * (θ ^ 13)⁻¹ * L ^ 4 = (1000 * P) ^ 2 * u := by
      rw [hP, hθu, inv_pow, inv_inv]; ring
    rw [hthr] at hn
    have hnpos : 0 < n := by
      have : 0 < (1000 * P) ^ 2 * u := by positivity
      linarith
    rw [div_le_iff₀ hnpos, hθu]
    have h1 : (N:ℝ) ^ 2 ≤ (2000 * P) ^ 2 := by gcongr
    have h2 : (2000 * P) ^ 2 = 4 * u⁻¹ * ((1000 * P) ^ 2 * u) := by field_simp; ring
    have h3 : 4 * u⁻¹ * ((1000 * P) ^ 2 * u) ≤ 4 * u⁻¹ * n := by gcongr
    linarith
