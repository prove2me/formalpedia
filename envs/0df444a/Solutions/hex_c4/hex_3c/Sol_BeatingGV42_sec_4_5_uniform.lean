-- Prove2me | solution 1 for BeatingGV42.sec_4_5_uniform
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:29:57.012515+00:00
-- url     : https://prove2.me/submissions/6713ffef-b6cd-4e41-a7f4-889e6d252586

import Mathlib
import Definitions.hex_50.hex_3c.Def_BeatingGV42_Fgap
import Definitions.hex_ef.hex_0c.Def_BeatingGV42_Psi
import Definitions.hex_79.hex_15.Def_BeatingGV42_aGV
import Theorems.hex_48.hex_7b.Thm_BeatingGV42_sec_4_5_identities
import Theorems.hex_05.hex_83.Thm_BeatingGV42_sec_4_5_inequalities

section
set_option autoImplicit false

namespace BeatingGV42.Dev.A

lemma ser (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    |(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + Real.log (1 - x)| ≤ x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx]; exact hx1) n
  rwa [abs_of_nonneg hx] at h

lemma log_eq_9_8 : Real.log (8 / 9) = 3 * Real.log 2 - 2 * Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Real.log_pow]; push_cast; ring

lemma log_eq_4_5 : Real.log (4 / 5) = 2 * Real.log 2 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

lemma log_eq_49_50 : Real.log (49 / 50) = 2 * Real.log 7 - Real.log 2 - 2 * Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (49 : ℝ) = 7 ^ 2 by norm_num,
    show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]; push_cast; ring

lemma log_eq_39_40 : Real.log (39 / 40) =
    Real.log 3 + Real.log 13 - 3 * Real.log 2 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (39 : ℝ) = 3 * 13 by norm_num,
    show (40 : ℝ) = 2 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring

lemma log_eq_40_41 : Real.log (40 / 41) = 3 * Real.log 2 + Real.log 5 - Real.log 41 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (40 : ℝ) = 2 ^ 3 * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring

lemma log_eq_60_61 : Real.log (60 / 61) =
    2 * Real.log 2 + Real.log 3 + Real.log 5 - Real.log 61 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (60 : ℝ) = 2 ^ 2 * 3 * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]; push_cast; ring

lemma prime_logs :
    |Real.log 2 - 0.6931471806| ≤ 1 / 10 ^ 8 ∧ |Real.log 3 - 1.0986122887| ≤ 1 / 10 ^ 8 ∧
    |Real.log 5 - 1.6094379124| ≤ 1 / 10 ^ 8 ∧ |Real.log 7 - 1.9459101491| ≤ 1 / 10 ^ 8 ∧
    |Real.log 13 - 2.5649493575| ≤ 1 / 10 ^ 8 ∧ |Real.log 41 - 3.7135720667| ≤ 1 / 10 ^ 8 ∧
    |Real.log 61 - 4.1108738642| ≤ 1 / 10 ^ 8 := by
  have h2 : |Real.log 2 - 287209 / 414355| ≤ 1 / 10 ^ 10 := Real.log_two_near_10
  have s9 := ser (1 / 9) (by norm_num) (by norm_num) 9
  have s5 := ser (1 / 5) (by norm_num) (by norm_num) 12
  have s50 := ser (1 / 50) (by norm_num) (by norm_num) 5
  have s40 := ser (1 / 40) (by norm_num) (by norm_num) 5
  have s41 := ser (1 / 41) (by norm_num) (by norm_num) 5
  have s61 := ser (1 / 61) (by norm_num) (by norm_num) 5
  rw [show (1 : ℝ) - 1 / 9 = 8 / 9 by norm_num, log_eq_9_8] at s9
  rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, log_eq_4_5] at s5
  rw [show (1 : ℝ) - 1 / 50 = 49 / 50 by norm_num, log_eq_49_50] at s50
  rw [show (1 : ℝ) - 1 / 40 = 39 / 40 by norm_num, log_eq_39_40] at s40
  rw [show (1 : ℝ) - 1 / 41 = 40 / 41 by norm_num, log_eq_40_41] at s41
  rw [show (1 : ℝ) - 1 / 61 = 60 / 61 by norm_num, log_eq_60_61] at s61
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s9 s5 s50 s40 s41 s61
  rw [abs_le] at h2 s9 s5 s50 s40 s41 s61
  norm_num at h2 s9 s5 s50 s40 s41 s61
  simp only [abs_le]
  repeat' apply And.intro
  all_goals linarith [h2.1, h2.2, s9.1, s9.2, s5.1, s5.2, s50.1, s50.2, s40.1, s40.2, s41.1, s41.2, s61.1, s61.2]

lemma log_eq_39_100 : Real.log (39 / 100) =
    Real.log 3 + Real.log 13 - 2 * Real.log 2 - 2 * Real.log 5 := by
  rw [show (39 / 100 : ℝ) = (3 * 13) / (2 ^ 2 * 5 ^ 2) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring

lemma log_eq_61_100 : Real.log (61 / 100) =
    Real.log 61 - 2 * Real.log 2 - 2 * Real.log 5 := by
  rw [show (100 : ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]; push_cast; ring

lemma log_eq_12_25 : Real.log (12 / 25) =
    2 * Real.log 2 + Real.log 3 - 2 * Real.log 5 := by
  rw [show (12 / 25 : ℝ) = (2 ^ 2 * 3) / 5 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]; push_cast; ring

lemma log_eq_13_25 : Real.log (13 / 25) = Real.log 13 - 2 * Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

lemma log_49 : Real.log 49 = 2 * Real.log 7 := by
  rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

lemma F_left : (5 : ℝ) / 10 ^ 5 ≤ Fgap (39 / 100) := by
  obtain ⟨b2, b3, b5, b7, b13, b41, b61⟩ := prime_logs
  rw [abs_le] at b2 b3 b5 b7 b13 b41 b61
  unfold Fgap Real.binEntropy
  rw [show (1 : ℝ) - 39 / 100 = 61 / 100 by norm_num, Real.log_inv, Real.log_inv,
    log_eq_39_100, log_eq_61_100, log_49]
  norm_num at *
  linarith [b2.1, b2.2, b3.1, b3.2, b5.1, b5.2, b7.1, b7.2, b13.1, b13.2, b41.1, b41.2, b61.1, b61.2]

lemma F_right : (5 : ℝ) / 10 ^ 5 ≤ Fgap (48 / 100) := by
  obtain ⟨b2, b3, b5, b7, b13, b41, b61⟩ := prime_logs
  rw [abs_le] at b2 b3 b5 b7 b13 b41 b61
  unfold Fgap Real.binEntropy
  rw [show (1 : ℝ) - 48 / 100 = 13 / 25 by norm_num, show (48 / 100 : ℝ) = 12 / 25 by norm_num,
    Real.log_inv, Real.log_inv, log_eq_12_25, log_eq_13_25, log_49]
  norm_num at *
  linarith [b2.1, b2.2, b3.1, b3.2, b5.1, b5.2, b7.1, b7.2, b13.1, b13.2, b41.1, b41.2, b61.1, b61.2]

lemma F_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Fgap := by
  have h1 := Real.strictConcave_binEntropy.concaveOn
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun δ : ℝ => (Real.log 41 - 49 / 48 * Real.log 49) * δ - 7 / 48 * Real.log 49) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    apply le_of_eq; ring
  have := h1.add h2
  have heq : Fgap = Real.binEntropy + fun δ : ℝ =>
      (Real.log 41 - 49 / 48 * Real.log 49) * δ - 7 / 48 * Real.log 49 := by
    funext δ
    simp only [Fgap, Pi.add_apply]; ring
  rw [heq]; exact this

lemma F_lower (δ : ℝ) (hδ : δ ∈ Set.Icc (39 / 100 : ℝ) (48 / 100)) : (5 : ℝ) / 10 ^ 5 ≤ Fgap δ := by
  have := F_concave.min_le_of_mem_Icc (x := 39 / 100) (y := 48 / 100) (z := δ)
    (by norm_num) (by norm_num) hδ
  exact le_trans (le_min F_left F_right) this

end BeatingGV42.Dev.A
end

section
set_option autoImplicit false

namespace BeatingGV42.Dev.C

lemma psi_diff (a x t : ℝ) :
    Psi 49 42 a t x = Psi 49 42 a (1 / 49) x - (a + x - 1) * (Real.log t - Real.log (1 / 49)) -
      (1 - x) * (Real.log (1 - t) - Real.log (1 - 1 / 49)) := by
  unfold Psi; ring

lemma log49_le : Real.log 49 ≤ 39 / 10 := by
  obtain ⟨-, -, -, b7, -⟩ := Dev.A.prime_logs
  rw [abs_le] at b7
  rw [Dev.A.log_49]
  norm_num at b7
  linarith [b7.2]

lemma log49_pos : 0 < Real.log 49 := Real.log_pos (by norm_num)

/-- the key estimate at `t₀ = (1 - 10⁻⁴)/49`. -/
lemma psi_neg (δ : ℝ) (hδ : δ ∈ Set.Icc (39 / 100 : ℝ) (48 / 100)) :
    Psi 49 42 (aGV δ) ((1 - 1 / 10 ^ 4) / 49) δ ≤ -(1 / 10 ^ 9) := by
  have hF := Dev.A.F_lower δ hδ
  obtain ⟨hl, hr⟩ := hδ
  obtain ⟨-, a1, a2, -, -, -, -⟩ := (sec_4_5_inequalities).2.2.2 δ ⟨hl, hr⟩
  have h0 := ((sec_4_5_identities δ (by linarith) (by linarith)).2.2.1)
  have l49 := log49_pos
  have l49' := log49_le
  rw [psi_diff, h0]
  have e1 : Real.log ((1 - 1 / 10 ^ 4) / 49) - Real.log (1 / 49) = Real.log (1 - 1 / 10 ^ 4) := by
    rw [show ((1 - 1 / 10 ^ 4) / 49 : ℝ) = (1 - 1 / 10 ^ 4) * (1 / 49) by ring,
      Real.log_mul (by norm_num) (by norm_num)]; ring
  have e2 : Real.log (1 - (1 - 1 / 10 ^ 4) / 49) - Real.log (1 - 1 / 49) =
      Real.log (1 + 1 / 10 ^ 4 / 48) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [e1, e2]
  have b1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - 1 / 10 ^ 4 by norm_num)
  have b2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + 1 / 10 ^ 4 / 48 by norm_num)
  norm_num at b1 b2
  -- A = aGV δ + δ - 1 ≥ 0, B = 1 - δ, and B - 48 A ≥ 48 F / ln 49
  have hA : 0 ≤ aGV δ + δ - 1 := by linarith
  have hrel : (1 - δ) / 48 - (aGV δ + δ - 1) = Fgap δ / Real.log 49 := by
    unfold aGV Fgap; field_simp; ring
  have hc : (5 : ℝ) / 10 ^ 5 / (39 / 10) ≤ Fgap δ / Real.log 49 := by
    calc (5 : ℝ) / 10 ^ 5 / (39 / 10) ≤ Fgap δ / (39 / 10) := by gcongr
      _ ≤ Fgap δ / Real.log 49 := by
        apply div_le_div_of_nonneg_left (by linarith) l49 l49'
  rw [← hrel] at hc
  norm_num at hc
  have hB : 1 - δ ≤ 61 / 100 := by linarith
  nlinarith [mul_nonneg hA (by norm_num : (0:ℝ) ≤ 1)]

lemma log_t0_ge : -4 ≤ Real.log ((1 - 1 / 10 ^ 4) / 49) := by
  have b1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - 1 / 10 ^ 4 by norm_num)
  norm_num at b1
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [log49_le]

lemma psi_shift (a ε x t : ℝ) : Psi 49 42 (a + ε) t x = Psi 49 42 a t x - ε * Real.log t := by
  unfold Psi; ring

end BeatingGV42.Dev.C
end

section
set_option autoImplicit false

namespace BeatingGV42

theorem chk_sec_4_5_uniform :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 / 49 ∧
      (∀ δ ∈ Set.Icc (39 / 100 : ℝ) (48 / 100), Psi 49 42 (aGV δ) t₀ δ < 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ ∈ Set.Icc (39 / 100 : ℝ) (48 / 100),
        aGV δ + ε < 1 ∧ Psi 49 42 (aGV δ + ε) t₀ δ < 0 := by
  refine ⟨(1 - 1 / 10 ^ 4) / 49, by norm_num, by norm_num, fun δ hδ => ?_,
    1 / 10 ^ 10, by norm_num, fun δ hδ => ?_⟩
  · have := Dev.C.psi_neg δ hδ
    linarith
  · obtain ⟨hl, hr⟩ := hδ
    obtain ⟨-, a1, a2, a3, a4, -, -⟩ := (sec_4_5_inequalities).2.2.2 δ ⟨hl, hr⟩
    refine ⟨by linarith, ?_⟩
    have := Dev.C.psi_neg δ ⟨hl, hr⟩
    rw [Dev.C.psi_shift]
    have := Dev.C.log_t0_ge
    nlinarith

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_sec_4_5_uniform := @BeatingGV42.chk_sec_4_5_uniform
