-- Prove2me | solution 1 for ChoresWMMS.canonical_strict_halving
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:15.281477+00:00
-- url     : https://prove2.me/submissions/b573e695-baab-4ec5-8942-ddbeb8fd3d1f

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

open ChoresWMMS

theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) :
    (∀ (i : Fin n) (e : Fin m) (l : Fin n), I.w l < I.v i e → 2 * I.w l ≤ I.v i e) ∧
    (∀ (i : Fin n) (e : Fin m) (l : Fin n), I.v i e < I.w l → 2 * I.v i e ≤ I.w l) ∧
    (∀ (i j : Fin n) (e e' : Fin m), I.v j e' < I.v i e → 2 * I.v j e' ≤ I.v i e) ∧
    (∀ (k l : Fin n), I.w l < I.w k → 2 * I.w l ≤ I.w k) := by
  obtain ⟨⟨hwpos, -⟩, -, -, hw, -, hv, -, -⟩ := hI
  have hc : 0 < I.w 0 := hwpos 0
  have core : ∀ a b : ℕ, I.w 0 / 2 ^ a < I.w 0 / 2 ^ b → 2 * (I.w 0 / 2 ^ a) ≤ I.w 0 / 2 ^ b := by
    intro a b hlt
    have hba : b < a := by
      by_contra hab
      push Not at hab
      have : I.w 0 / 2 ^ b ≤ I.w 0 / 2 ^ a :=
        div_le_div_of_nonneg_left hc.le (by positivity) (pow_le_pow_right₀ (by norm_num) hab)
      linarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hba
    have h2 : (2 : ℝ) ≤ 2 ^ (d + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show b + d + 1 = b + (d + 1) by ring, pow_add]
    rw [show 2 * (I.w 0 / (2 ^ b * 2 ^ (d + 1))) = (I.w 0 / 2 ^ b) * (2 / 2 ^ (d + 1)) by
      field_simp]
    have hpos : 0 < I.w 0 / 2 ^ b := by positivity
    have : 2 / (2 : ℝ) ^ (d + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact h2
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i e l hlt
    obtain ⟨a, ha⟩ := hw l; obtain ⟨b, hb⟩ := hv i e
    rw [ha, hb] at hlt ⊢; exact core a b hlt
  · intro i e l hlt
    obtain ⟨a, ha⟩ := hv i e; obtain ⟨b, hb⟩ := hw l
    rw [ha, hb] at hlt ⊢; exact core a b hlt
  · intro i j e e' hlt
    obtain ⟨a, ha⟩ := hv j e'; obtain ⟨b, hb⟩ := hv i e
    rw [ha, hb] at hlt ⊢; exact core a b hlt
  · intro k l hlt
    obtain ⟨a, ha⟩ := hw l; obtain ⟨b, hb⟩ := hw k
    rw [ha, hb] at hlt ⊢; exact core a b hlt
