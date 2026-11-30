-- Prove2me | solution 1 for Kyprianou.Ch05.countablePositiveHitClockNearV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:32:26.921228+00:00
-- url     : https://prove2.me/submissions/6b573004-ea1e-4856-bc17-89e05e30cf5b

import Mathlib.Data.ENNReal.Operations
import Mathlib.Order.CompleteLattice.Lemmas
open Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- An infimum over singleton hitting clocks can be approximated by
actual positive hitting times. -/
theorem solution
    (f : ℝ≥0 → ℝ) (y : ℕ → ℝ) (s : ℝ≥0)
    (hs : (⨅ j : ℕ, sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t | 0 < t ∧ f t = y j})) = (s : WithTop ℝ≥0)) :
    (∀ j t, 0 < t → f t = y j → s ≤ t) ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ j : ℕ, ∃ t : ℝ≥0,
      0 < t ∧ s ≤ t ∧ t < s + ε ∧ f t = y j := by
  let T (j : ℕ) := sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
    {t | 0 < t ∧ f t = y j})
  have hlow (j : ℕ) (t : ℝ≥0) (ht : 0 < t) (h : f t = y j) : s ≤ t := by
    apply WithTop.coe_le_coe.mp
    rw [← hs]
    exact (iInf_le T j).trans (sInf_le ⟨t, ⟨ht, h⟩, rfl⟩)
  refine ⟨hlow, ?_⟩
  intro ε hε
  have hlt : (⨅ j, T j) < ((s + ε : ℝ≥0) : WithTop ℝ≥0) := by
    rw [show (⨅ j, T j) = (s : WithTop ℝ≥0) from hs]
    exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right s hε)
  obtain ⟨j, hj⟩ := iInf_lt_iff.mp hlt
  obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := sInf_lt_iff.mp hj
  exact ⟨j, t, ht.1, hlow j t ht.1 ht.2, WithTop.coe_lt_coe.mp hlt, ht.2⟩
