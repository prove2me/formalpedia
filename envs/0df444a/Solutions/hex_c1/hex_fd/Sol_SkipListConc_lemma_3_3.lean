-- Prove2me | solution 1 for SkipListConc.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:33:14.486196+00:00
-- url     : https://prove2.me/submissions/51296281-e0ac-4520-9c0c-aca61be7049a

import Mathlib
import Definitions.hex_b7.hex_fa.Def_SkipListConc_IsThick

section
namespace SkipListConc.Dev.L33

open SkipListConc

lemma part_i (β : ℝ) (μ : ℕ → ℝ) (hμ : IsThick β μ) (r₀ : ℕ) (hr : 1 ≤ r₀)
    (hT : 0 < ∑' r, Set.indicator {r : ℕ | r₀ ≤ r} μ r) :
    IsThick β (fun r => if r₀ ≤ r then μ r / ∑' s, Set.indicator {s : ℕ | r₀ ≤ s} μ s
          else 0) := by
  obtain ⟨hb0, hb1, hnn, h0, hsum, hth⟩ := hμ
  set T := ∑' s, Set.indicator {s : ℕ | r₀ ≤ s} μ s with hTdef
  have hsumm : Summable (Set.indicator {s : ℕ | r₀ ≤ s} μ) := hsum.summable.indicator _
  have hind : HasSum (Set.indicator {s : ℕ | r₀ ≤ s} μ) T := hsumm.hasSum
  refine ⟨hb0, hb1, ?_, ?_, ?_, ?_⟩
  · intro ℓ
    dsimp only
    split_ifs
    · exact div_nonneg (hnn _) hT.le
    · exact le_rfl
  · have : ¬ r₀ ≤ 0 := by omega
    simp [this]
  · have := hind.div_const T
    rw [div_self hT.ne'] at this
    have e : (fun r : ℕ => if r₀ ≤ r then μ r / T else 0) =
        fun i => {s : ℕ | r₀ ≤ s}.indicator μ i / T := by
      funext r
      by_cases h : r₀ ≤ r <;> simp [h, Set.indicator]
    rw [e]; exact this
  · intro ℓ hℓ
    dsimp only
    by_cases h : r₀ ≤ ℓ - 1
    · have h2 : r₀ ≤ ℓ := by omega
      simp only [h, h2, if_true]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hth ℓ hℓ) hT.le
    · have : ¬ r₀ ≤ ℓ - 1 := h
      simp only [this, if_false, mul_zero]
      split_ifs
      · exact div_nonneg (hnn _) hT.le
      · exact le_rfl

lemma part_ii (β : ℝ) (μ : ℕ → ℝ) (hμ : IsThick β μ) (d : ℕ) :
    IsThick β (fun r => if d < r then μ (r - d) else 0) := by
  obtain ⟨hb0, hb1, hnn, h0, hsum, hth⟩ := hμ
  refine ⟨hb0, hb1, ?_, ?_, ?_, ?_⟩
  · intro ℓ
    dsimp only
    split_ifs
    · exact hnn _
    · exact le_rfl
  · simp
  · rw [← hasSum_nat_add_iff' d]
    have e : ∀ n : ℕ, (if d < n + d then μ (n + d - d) else 0) = μ n := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [h0]
      · have : d < n + d := by omega
        simp [this]
    simp only [e]
    have : ∑ i ∈ Finset.range d, (if d < i then μ (i - d) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := Finset.mem_range.1 hi
      have : ¬ d < i := by omega
      simp [this]
    rw [this, sub_zero]
    exact hsum
  · intro ℓ hℓ
    dsimp only
    by_cases h : d < ℓ - 1
    · have h2 : d < ℓ := by omega
      simp only [h, h2, if_true]
      have := hth (ℓ - d) (by omega)
      have e : ℓ - d - 1 = ℓ - 1 - d := by omega
      rwa [e] at this
    · simp only [h, if_false, mul_zero]
      split_ifs
      · exact hnn _
      · exact le_rfl

lemma main (β : ℝ) (μ : ℕ → ℝ) (hμ : IsThick β μ) :
    (∀ r₀ : ℕ, 1 ≤ r₀ → 0 < ∑' r, Set.indicator {r : ℕ | r₀ ≤ r} μ r →
        IsThick β (fun r => if r₀ ≤ r then μ r / ∑' s, Set.indicator {s : ℕ | r₀ ≤ s} μ s
          else 0)) ∧
      ∀ d : ℕ, IsThick β (fun r => if d < r then μ (r - d) else 0) :=
  ⟨fun r₀ hr hT => part_i β μ hμ r₀ hr hT, fun d => part_ii β μ hμ d⟩

end SkipListConc.Dev.L33

namespace SkipListConc

theorem chk_lemma_3_3 (β : ℝ) (μ : ℕ → ℝ) (hμ : IsThick β μ) :
    (∀ r₀ : ℕ, 1 ≤ r₀ → 0 < ∑' r, Set.indicator {r : ℕ | r₀ ≤ r} μ r →
        IsThick β (fun r => if r₀ ≤ r then μ r / ∑' s, Set.indicator {s : ℕ | r₀ ≤ s} μ s
          else 0)) ∧
      ∀ d : ℕ, IsThick β (fun r => if d < r then μ (r - d) else 0) :=
  Dev.L33.main β μ hμ

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_3_3 := @SkipListConc.chk_lemma_3_3
