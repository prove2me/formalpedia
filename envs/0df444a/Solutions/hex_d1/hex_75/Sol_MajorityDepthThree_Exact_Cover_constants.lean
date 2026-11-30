-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.constants
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:25:39.151919+00:00
-- url     : https://prove2.me/submissions/b5f3155c-2926-4922-a2c8-56da28c24466

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.ENGAAux

theorem enga_p_sq : p ^ 2 = 3 / 2 := by
  unfold p; rw [Real.sq_sqrt]; norm_num

theorem enga_p_pos : 0 < p := by
  unfold p; positivity

theorem enga_p_bounds : (1.2247 : ℝ) < p ∧ p < 1.2248 := by
  have h2 := enga_p_sq
  have hp := enga_p_pos
  constructor <;> nlinarith

theorem enga_q_eq : q = 1 / p := rfl

end MajorityDepthThree.Exact.ENGAAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.ENGAAux

theorem solution :
    q ^ 2 = 2 / 3 ∧ p * q = 1 ∧ r * q = 1 / 2 ∧ r = p / 2 ∧ 0 < q ∧ 0 < p ∧ 0 < r ∧
    (0.8164 : ℝ) < q ∧ q < 0.8165 ∧ (1.2247 : ℝ) < p ∧ p < 1.2248 ∧
    c₀ = 1 ∧ c₁ = 1 / (2 - q) ∧ c₂ = c₁ ^ 2 ∧ c₃ = r ∧
    (1 / 2 : ℝ) < c₃ ∧ c₃ < c₂ ∧ c₂ < c₁ ∧ c₁ < c₀ ∧
    isoFactor = (1 + q) / 2 ∧ 0 < isoFactor ∧ isoFactor < 1 ∧
    (∀ k, 1 / 2 < coverBudget k ∧ coverBudget k ≤ 1) ∧
    (∀ k l, k ≤ l → coverBudget l ≤ coverBudget k) ∧
    coverBudget 0 = 1 ∧ coverBudget 1 = c₁ ∧ coverBudget 2 = c₂ ∧
    (∀ k, 3 ≤ k → coverBudget k = c₃) := by
  have hp := enga_p_pos
  have hp2 := enga_p_sq
  obtain ⟨hpl, hpu⟩ := enga_p_bounds
  have hpq : p * q = 1 := by unfold q; field_simp
  have hq2 : q ^ 2 = 2 / 3 := by
    have : q = 1 / p := rfl
    rw [this, div_pow, hp2]; norm_num
  have hqpos : 0 < q := by unfold q; positivity
  have hql : (0.8164 : ℝ) < q := by nlinarith
  have hqu : q < 0.8165 := by nlinarith
  have hr : r = p / 2 := rfl
  have hrq : r * q = 1 / 2 := by rw [hr]; linarith [hpq]
  have hrpos : 0 < r := by rw [hr]; positivity
  have h2q : 0 < 2 - q := by linarith
  have hc1 : c₁ = 1 / (2 - q) := rfl
  have hc2 : c₂ = c₁ ^ 2 := rfl
  have hc3 : c₃ = r := rfl
  have hc0 : c₀ = 1 := rfl
  -- bounds on c₁
  have hc1l : (0.8448 : ℝ) < c₁ := by
    rw [hc1, lt_div_iff₀ h2q]; nlinarith
  have hc1u : c₁ < 0.8450 := by
    rw [hc1, div_lt_iff₀ h2q]; nlinarith
  have hc2l : (0.7136 : ℝ) < c₂ := by rw [hc2]; nlinarith
  have hc2u : c₂ < 0.7141 := by rw [hc2]; nlinarith
  have hc3l : (0.6123 : ℝ) < c₃ := by rw [hc3, hr]; linarith
  have hc3u : c₃ < 0.6125 := by rw [hc3, hr]; linarith
  have hbud : ∀ k, coverBudget k = if k = 0 then c₀ else if k = 1 then c₁ else
      if k = 2 then c₂ else c₃ := fun k => rfl
  have hb0 : coverBudget 0 = 1 := by rw [hbud]; simp [hc0]
  have hb1 : coverBudget 1 = c₁ := by rw [hbud]; simp
  have hb2 : coverBudget 2 = c₂ := by rw [hbud]; simp
  have hb3 : ∀ k, 3 ≤ k → coverBudget k = c₃ := by
    intro k hk; rw [hbud]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  -- monotonicity helper: express budget by cases
  have hcases : ∀ k, (k = 0 ∧ coverBudget k = 1) ∨ (k = 1 ∧ coverBudget k = c₁) ∨
      (k = 2 ∧ coverBudget k = c₂) ∨ (3 ≤ k ∧ coverBudget k = c₃) := by
    intro k
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k
      · exact Or.inl ⟨rfl, hb0⟩
      · exact Or.inr (Or.inl ⟨rfl, hb1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hb2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, hb3 k h⟩))
  refine ⟨hq2, hpq, hrq, hr, hqpos, hp, hrpos, hql, hqu, hpl, hpu, hc0, hc1, hc2, hc3,
    by linarith, by linarith, by linarith, by rw [hc0]; linarith, rfl,
    by unfold isoFactor; linarith, by unfold isoFactor; linarith, ?_, ?_, hb0, hb1, hb2, hb3⟩
  · intro k
    rcases hcases k with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;>
      constructor <;> linarith
  · intro k l hkl
    rcases hcases k with ⟨hk, h⟩ | ⟨hk, h⟩ | ⟨hk, h⟩ | ⟨hk, h⟩ <;>
    rcases hcases l with ⟨hl, h'⟩ | ⟨hl, h'⟩ | ⟨hl, h'⟩ | ⟨hl, h'⟩ <;>
      rw [h, h'] <;> linarith
