-- Prove2me | solution 1 for FoundationsML.MultiClass.lp_mcsvm_optimal_interpolation_exponent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:11.95905+00:00
-- url     : https://prove2.me/submissions/1a76cc00-230e-4434-b949-ccea4a6e3943

import Mathlib

open Real

namespace LDZR5Aux

lemma F_eq (c : ℕ) (hc : 1 ≤ c) (t : ℝ) (ht : 0 < t) :
    Real.sqrt t * (c : ℝ) ^ (1 / t) = Real.exp (1 / 2 * Real.log t + Real.log c / t) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  rw [Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, Real.rpow_def_of_pos hc0]
  congr 2 <;> ring

lemma glob (L t : ℝ) (hL : 0 < L) (ht : 0 < t) :
    1 / 2 * Real.log (2 * L) + 1 / 2 ≤ 1 / 2 * Real.log t + L / t := by
  have hs : 0 < t / (2 * L) := by positivity
  have h := Real.one_sub_inv_le_log_of_pos hs
  rw [Real.log_div ht.ne' (by positivity), inv_div] at h
  have : 2 * L / t = 2 * (L / t) := by ring
  rw [this] at h
  linarith

lemma mono (L a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * L) :
    1 / 2 * Real.log b + L / b ≤ 1 / 2 * Real.log a + L / a := by
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hr : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hb0.ne' ha.ne'] at hlog
  -- L/a - L/b = L (b - a)/(a b) ≥ (b/a - 1)/2 since 2L ≥ b
  have key : (b / a - 1) / 2 ≤ L / a - L / b := by
    have e : L / a - L / b = L * (b - a) / (a * b) := by field_simp
    rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : b / a - 1 = (b - a) / a := by field_simp
    rw [this, div_mul_eq_mul_div, div_le_iff₀ ha]
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hb), mul_pos ha hb0]
  linarith

end LDZR5Aux

open LDZR5Aux

theorem solution (c : ℕ) (hc : 2 ≤ c) (p : ℝ) (hp : 1 ≤ p) :
    let L := Real.log c
    let f : ℝ → ℝ := fun q => Real.sqrt (q / (q - 1)) * (c : ℝ) ^ ((q - 1) / q)
    let D := {q : ℝ | p ≤ q ∧ 1 < q}
    (2 * L / (2 * L - 1) < p →
      IsLeast (f '' D) (Real.sqrt (p / (p - 1)) * (c : ℝ) ^ (1 - 1 / p))) ∧
    (p ≤ 2 * L / (2 * L - 1) → IsLeast (f '' D) (Real.sqrt (2 * Real.exp 1 * L))) := by
  intro L f D
  have hc1 : 1 ≤ c := by omega
  have hL2 : 1 / 2 < L := by
    have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hc)
    have := Real.log_two_gt_d9
    linarith
  have hL : 0 < L := by linarith
  have h2L : 0 < 2 * L - 1 := by linarith
  -- f q = exp(...) of the conjugate exponent
  have hf : ∀ q, 1 < q → f q = Real.exp (1 / 2 * Real.log (q / (q - 1)) + L / (q / (q - 1))) := by
    intro q hq
    have ht : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
    rw [← F_eq c hc1 _ ht]
    simp only [f]
    congr 2
    field_simp
  refine ⟨fun hpA => ?_, fun hpB => ?_⟩
  · have hτ1 : 1 < 2 * L / (2 * L - 1) := by rw [one_lt_div h2L]; linarith
    have hp1 : 1 < p := lt_trans hτ1 hpA
    have hs : p / (p - 1) < 2 * L := by
      rw [div_lt_iff₀ (by linarith)]
      rw [div_lt_iff₀ h2L] at hpA
      linarith
    refine ⟨⟨p, ⟨le_rfl, hp1⟩, ?_⟩, ?_⟩
    · simp only [f]
      congr 2
      field_simp
    · rintro _ ⟨q, ⟨hpq, hq1⟩, rfl⟩
      have e1 : Real.sqrt (p / (p - 1)) * (c : ℝ) ^ (1 - 1 / p) = f p := by
        simp only [f]; congr 2; field_simp
      rw [e1, hf p hp1, hf q hq1]
      apply Real.exp_le_exp.2
      apply mono L
      · exact div_pos (by linarith) (by linarith)
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · exact hs.le
  · set q0 := 2 * L / (2 * L - 1) with hq0
    have hq01 : 1 < q0 := by rw [hq0, one_lt_div h2L]; linarith
    have ht0 : q0 / (q0 - 1) = 2 * L := by
      rw [hq0]; field_simp; ring
    have hval : Real.sqrt (2 * Real.exp 1 * L) = Real.exp (1 / 2 * Real.log (2 * L) + 1 / 2) := by
      rw [Real.exp_add, show 2 * Real.exp 1 * L = (2 * L) * Real.exp 1 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity), Real.log_exp]
      congr 2 <;> ring
    refine ⟨⟨q0, ⟨hpB, hq01⟩, ?_⟩, ?_⟩
    · rw [hf q0 hq01, ht0, hval]
      congr 1
      field_simp
    · rintro _ ⟨q, ⟨_, hq1⟩, rfl⟩
      rw [hval, hf q hq1]
      exact Real.exp_le_exp.2 (glob L _ hL (div_pos (by linarith) (by linarith)))
