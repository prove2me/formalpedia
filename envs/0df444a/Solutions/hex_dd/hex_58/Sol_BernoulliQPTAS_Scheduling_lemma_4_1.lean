-- Prove2me | solution 1 for BernoulliQPTAS.Scheduling.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:35:40.108994+00:00
-- url     : https://prove2.me/submissions/b3533c00-11f3-46ed-8eae-ad4bfd74e246

import Definitions.hex_f0.hex_a3.Def_BernoulliQPTAS_Scheduling_ReleaseDP

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

open BernoulliQPTAS.Scheduling in
theorem solution (p : ℚ) (hp : 0 < p) (K : ℕ) (hK : 1 ≤ K) :
    (∀ s : ℝ, 0 ≤ s → s + p ≤ reuseReal p K s ∧
      reuseReal p K s < s + (1 + 1 / (K : ℝ)) * p) ∧
    MonotoneOn (reuseReal p K) (Set.Ici 0) ∧
    (∀ s : ℝ, 0 ≤ s → ∃ z : ℤ, reuseReal p K s = (z : ℝ) * (p / K)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hg : (0 : ℝ) < (p : ℝ) / K := div_pos hpR hKR
  have hgK : ((p : ℝ) / K) * K = p := by field_simp
  refine ⟨fun s _ => ⟨?_, ?_⟩, ?_, fun s _ => ⟨⌈s / ((p : ℝ) / K)⌉ + K, ?_⟩⟩
  · unfold reuseReal
    have h1 : s / ((p : ℝ) / K) ≤ (⌈s / ((p : ℝ) / K)⌉ : ℝ) := Int.le_ceil _
    have h2 : s ≤ ((p : ℝ) / K) * (⌈s / ((p : ℝ) / K)⌉ : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hg.le
      rwa [mul_div_cancel₀ _ hg.ne'] at this
    nlinarith
  · unfold reuseReal
    have h1 : (⌈s / ((p : ℝ) / K)⌉ : ℝ) < s / ((p : ℝ) / K) + 1 := Int.ceil_lt_add_one _
    have h2 : ((p : ℝ) / K) * (⌈s / ((p : ℝ) / K)⌉ : ℝ) < s + (p : ℝ) / K := by
      have := mul_lt_mul_of_pos_left h1 hg
      rwa [mul_add, mul_div_cancel₀ _ hg.ne', mul_one] at this
    have h3 : (1 + 1 / (K : ℝ)) * p = p + (p : ℝ) / K := by field_simp
    rw [h3]; nlinarith
  · intro s _ t _ hst
    unfold reuseReal
    apply mul_le_mul_of_nonneg_left _ hg.le
    have : (⌈s / ((p : ℝ) / K)⌉ : ℝ) ≤ (⌈t / ((p : ℝ) / K)⌉ : ℝ) := by
      exact_mod_cast Int.ceil_mono (div_le_div_of_nonneg_right hst hg.le)
    linarith
  · unfold reuseReal; push_cast; ring
