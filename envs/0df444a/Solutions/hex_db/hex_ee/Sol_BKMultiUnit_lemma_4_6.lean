-- Prove2me | solution 1 for BKMultiUnit.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:54:03.346876+00:00
-- url     : https://prove2.me/submissions/a41114c5-1479-4aa7-a387-c106f1d29ef7

import Theorems.hex_86.hex_22.Thm_BKMultiUnit_lemma_E_9
open BKMultiUnit

theorem solution (m n k : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (Γ : ℝ) (hΓ : Γ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ qd ∈ Set.Icc (0 : ℝ) 1,
      (∀ q ∈ Set.Icc 0 qd,
        Γ * n * orderStatDensity m (n - 1) q ≤ ((n + k : ℕ) : ℝ) * orderStatDensity m (n + k - 1) q) ∧
      (∀ q ∈ Set.Icc qd 1,
        (q = 1 → ¬ (k = 0 ∧ n = m + 1 ∧ Γ < 1) ∧ ¬ (k = 1 ∧ n = m)) →
        ((n + k : ℕ) : ℝ) * orderStatDensity m (n + k - 1) q ≤ Γ * n * orderStatDensity m (n - 1) q) := by
  obtain ⟨d,hd,lo,hi⟩ := lemma_E_9 m n k m hm le_rfl hmn Γ hΓ
  refine ⟨d,hd,lo,?_⟩
  intro q hq he
  apply hi q hq
  intro h
  obtain ⟨h₁,h₂⟩ := he h
  refine ⟨?_,h₂⟩
  rintro ⟨hk,hn,heq | hlt⟩
  · omega
  · exact h₁ ⟨hk,hn,hlt⟩
