-- Prove2me | solution 1 for ElliottHalberstam.transfer
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:19:32.868562+00:00
-- url     : https://prove2.me/submissions/cadc4514-d294-4189-8b7b-19d2bbfc3dfa

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow
import Theorems.hex_85.hex_1f.Thm_ElliottHalberstam_exists_div_log_rpow_le

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {E₁ E₂ : ℕ → ℕ → ℝ} {α w : ℕ → ℝ} {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ')
    (hθ'1 : θ' ≤ 1) (h1nn : ∀ n q, 0 ≤ E₁ n q)
    (hα : ∀ N, 2 ≤ N → 0 ≤ α N) (hw : ∀ n, 2 ≤ n → 0 ≤ w n)
    (htot : ∀ N, 2 ≤ N → α N + ∑ n ∈ Ico 2 N, w n ≤ 2 * (2 + Real.log N))
    (hAbel : ∀ N q, 2 ≤ N → 1 ≤ q → E₂ N q ≤ α N * E₁ N q + ∑ n ∈ Ico 2 N, w n * E₁ n q)
    (htriv : ∀ n N Q : ℕ, 2 ≤ n → n ≤ N → Q ≤ N + 1 →
      ∑ q ∈ Icc 1 Q, E₁ n q ≤ 5 * (2 + Real.log N) ^ 3 * (n + Q))
    (hsrc : ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ n : ℕ, 2 < n →
      ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ θ'⌋₊, E₁ n q ≤ C * n / Real.log n ^ A)
    {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ N Q : ℕ, 2 ≤ N → (Q : ℝ) ≤ ((N : ℝ) + 1) ^ θ →
      ∑ q ∈ Icc 1 Q, E₂ N q ≤ C * N / Real.log N ^ A := by
  have hθ'0 : 0 < θ' := hθ.trans hθθ'
  set η : ℝ := θ / θ' with hη
  have hη0 : 0 < η := div_pos hθ hθ'0
  have hη1 : η < 1 := by rw [hη, div_lt_one hθ'0]; exact hθθ'
  have hθη : θ ≤ η := by rw [hη, le_div_iff₀ hθ'0]; nlinarith
  obtain ⟨C₁, hC₁, hs⟩ := hsrc (A + 1) (by linarith)
  obtain ⟨K₁, hK₁, hm⟩ := exists_div_log_rpow_le (A := A + 1) (by linarith)
  obtain ⟨K₂, hK₂, hp⟩ :=
    exists_polylog_le_rpow (B := A + 4) (δ := 1 - η) (by linarith) (by linarith)
  refine ⟨8 * (C₁ * K₁) + 40 * K₂, by positivity, fun N Q hN hQ ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hl2 := Real.log_two_gt_d9
  set ℓ : ℝ := 2 + Real.log N with hℓ
  have hℓ2 : 2 ≤ ℓ := by rw [hℓ]; linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hN0.le η
  have hNη1 : 1 ≤ (N : ℝ) ^ η := Real.one_le_rpow hN1 hη0.le
  have h2η : (2 : ℝ) ^ η ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hη1.le
    rwa [Real.rpow_one] at this
  have hQ2 : (Q : ℝ) ≤ 2 * (N : ℝ) ^ η := by
    calc (Q : ℝ) ≤ ((N : ℝ) + 1) ^ θ := hQ
      _ ≤ (2 * (N : ℝ)) ^ θ := Real.rpow_le_rpow (by positivity) (by linarith) hθ.le
      _ ≤ (2 * (N : ℝ)) ^ η := Real.rpow_le_rpow_of_exponent_le (by linarith) hθη
      _ = 2 ^ η * (N : ℝ) ^ η := Real.mul_rpow (by norm_num) hN0.le
      _ ≤ 2 * (N : ℝ) ^ η := mul_le_mul_of_nonneg_right h2η hNη0
  have hQN : Q ≤ N + 1 := by
    have h1 : ((N : ℝ) + 1) ^ θ ≤ ((N : ℝ) + 1) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (hθθ'.le.trans hθ'1)
    rw [Real.rpow_one] at h1
    exact_mod_cast hQ.trans h1
  set M : ℝ := C₁ * K₁ * N / Real.log N ^ (A + 1) + 20 * ℓ ^ 3 * (N : ℝ) ^ η with hM
  have hM1 : 0 ≤ C₁ * K₁ * N / Real.log N ^ (A + 1) := by positivity
  have hM2 : 0 ≤ 20 * ℓ ^ 3 * (N : ℝ) ^ η := by positivity
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hS : ∀ n : ℕ, 2 ≤ n → n ≤ N → ∑ q ∈ Icc 1 Q, E₁ n q ≤ M := by
    intro n hn hnN
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnNR : (n : ℝ) ≤ N := by exact_mod_cast hnN
    by_cases hP : Q ≤ ⌊(n : ℝ) ^ θ'⌋₊ ∧ 2 < n
    · calc ∑ q ∈ Icc 1 Q, E₁ n q ≤ ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ θ'⌋₊, E₁ n q :=
            sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hP.1) fun q _ _ ↦ h1nn n q
        _ ≤ C₁ * n / Real.log n ^ (A + 1) := hs n hP.2
        _ = C₁ * (n / Real.log n ^ (A + 1)) := by ring
        _ ≤ C₁ * (K₁ * N / Real.log N ^ (A + 1)) :=
            mul_le_mul_of_nonneg_left (hm n N hnR hnNR) hC₁.le
        _ = C₁ * K₁ * N / Real.log N ^ (A + 1) := by ring
        _ ≤ M := by rw [hM]; linarith
    · have hn2 : (n : ℝ) ≤ 2 * (N : ℝ) ^ η := by
        rcases eq_or_lt_of_le hn with h2 | h2
        · rw [← h2]; push_cast; linarith
        · have hlt : ⌊(n : ℝ) ^ θ'⌋₊ < Q := by
            by_contra hc; exact hP ⟨not_lt.1 hc, h2⟩
          have h1 : (n : ℝ) ^ θ' < Q := (Nat.floor_lt (by positivity)).1 hlt
          have h3 : (n : ℝ) ^ θ' < (2 * (N : ℝ)) ^ θ :=
            h1.trans_le (hQ.trans (Real.rpow_le_rpow (by positivity) (by linarith) hθ.le))
          have h4 : ((n : ℝ) ^ θ') ^ (1 / θ') < ((2 * (N : ℝ)) ^ θ) ^ (1 / θ') :=
            Real.rpow_lt_rpow (by positivity) h3 (by positivity)
          rw [← Real.rpow_mul (Nat.cast_nonneg n),
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)),
            mul_one_div_cancel hθ'0.ne', Real.rpow_one, mul_one_div, ← hη,
            Real.mul_rpow (by norm_num) hN0.le] at h4
          nlinarith
      calc ∑ q ∈ Icc 1 Q, E₁ n q ≤ 5 * ℓ ^ 3 * (n + Q) := htriv n N Q hn hnN hQN
        _ ≤ 5 * ℓ ^ 3 * (2 * (N : ℝ) ^ η + 2 * (N : ℝ) ^ η) := by gcongr
        _ = 20 * ℓ ^ 3 * (N : ℝ) ^ η := by ring
        _ ≤ M := by rw [hM]; linarith
  have hsum : ∑ q ∈ Icc 1 Q, E₂ N q ≤ 2 * ℓ * M := by
    calc ∑ q ∈ Icc 1 Q, E₂ N q
        ≤ ∑ q ∈ Icc 1 Q, (α N * E₁ N q + ∑ n ∈ Ico 2 N, w n * E₁ n q) :=
          sum_le_sum fun q hq ↦ hAbel N q hN (mem_Icc.1 hq).1
      _ = α N * ∑ q ∈ Icc 1 Q, E₁ N q + ∑ n ∈ Ico 2 N, w n * ∑ q ∈ Icc 1 Q, E₁ n q := by
          rw [sum_add_distrib, ← mul_sum, sum_comm]
          simp only [mul_sum]
      _ ≤ α N * M + ∑ n ∈ Ico 2 N, w n * M := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hS N hN le_rfl) (hα N hN))
            (sum_le_sum fun n hn ↦ ?_)
          rw [mem_Ico] at hn
          exact mul_le_mul_of_nonneg_left (hS n hn.1 hn.2.le) (hw n hn.1)
      _ = (α N + ∑ n ∈ Ico 2 N, w n) * M := by rw [add_mul, sum_mul]
      _ ≤ 2 * ℓ * M := mul_le_mul_of_nonneg_right (htot N hN) hM0
  have hlogA : 0 < Real.log N ^ A := Real.rpow_pos_of_pos hlogN A
  have e1 : Real.log N ^ (A + 1) = Real.log N ^ A * Real.log N :=
    Real.rpow_add_one hlogN.ne' A
  have p1 : 2 * ℓ * (C₁ * K₁ * N / Real.log N ^ (A + 1)) ≤
      8 * (C₁ * K₁) * N / Real.log N ^ A := by
    rw [e1, mul_div_assoc', div_le_div_iff₀ (by positivity) hlogA]
    have h4 : ℓ ≤ 4 * Real.log N := by rw [hℓ]; linarith
    have hpos : 0 ≤ C₁ * K₁ * N * Real.log N ^ A := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  have p2 : 2 * ℓ * (20 * ℓ ^ 3 * (N : ℝ) ^ η) ≤ 40 * K₂ * N / Real.log N ^ A := by
    have h := hp N hN1
    rw [← hℓ] at h
    have e2 : ℓ ^ (A + 4) = ℓ ^ A * ℓ ^ (4 : ℕ) := by
      rw [Real.rpow_add hℓ0, ← Real.rpow_natCast]; norm_num
    have e3 : (N : ℝ) ^ (1 - η) * (N : ℝ) ^ η = N := by
      rw [← Real.rpow_add hN0]; simp
    have hℓA : Real.log N ^ A ≤ ℓ ^ A :=
      Real.rpow_le_rpow hlogN.le (by rw [hℓ]; linarith) hA.le
    rw [le_div_iff₀ hlogA]
    calc 2 * ℓ * (20 * ℓ ^ 3 * (N : ℝ) ^ η) * Real.log N ^ A
        ≤ 2 * ℓ * (20 * ℓ ^ 3 * (N : ℝ) ^ η) * ℓ ^ A := by gcongr
      _ = 40 * (ℓ ^ A * ℓ ^ (4 : ℕ)) * (N : ℝ) ^ η := by ring
      _ ≤ 40 * (K₂ * (N : ℝ) ^ (1 - η)) * (N : ℝ) ^ η := by rw [← e2]; gcongr
      _ = 40 * K₂ * ((N : ℝ) ^ (1 - η) * (N : ℝ) ^ η) := by ring
      _ = 40 * K₂ * N := by rw [e3]
  calc ∑ q ∈ Icc 1 Q, E₂ N q ≤ 2 * ℓ * M := hsum
    _ = 2 * ℓ * (C₁ * K₁ * N / Real.log N ^ (A + 1)) +
        2 * ℓ * (20 * ℓ ^ 3 * (N : ℝ) ^ η) := by rw [hM]; ring
    _ ≤ 8 * (C₁ * K₁) * N / Real.log N ^ A + 40 * K₂ * N / Real.log N ^ A :=
        add_le_add p1 p2
    _ = (8 * (C₁ * K₁) + 40 * K₂) * N / Real.log N ^ A := by ring
