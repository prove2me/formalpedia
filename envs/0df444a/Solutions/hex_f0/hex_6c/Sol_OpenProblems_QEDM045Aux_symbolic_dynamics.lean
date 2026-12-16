-- Prove2me | solution 1 for OpenProblems.QEDM045Aux.symbolic_dynamics
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:40:35.361518+00:00
-- url     : https://prove2.me/submissions/3ca98eda-6e98-45f8-bd0e-2853ff16a81d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045
import Theorems.hex_5c.hex_2e.Thm_OpenProblems_QEDM045Aux_horseshoe_coding

set_option autoImplicit false
open OpenProblems.QEDM045

/-- A horseshoe coding for the flow yields, for every `n`, `2^n` coding points
whose first `n` iterates are pairwise `ε`-separated. -/
theorem solution (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ x : (Fin n → Bool) → R3,
      (∀ w, InBox (x w)) ∧
      ∀ w w', w ≠ w' → ∃ k : ℕ, k < n ∧
        ε < torusDist (Φ (k : ℝ) (x w)) (Φ (k : ℝ) (x w')) := by
  rcases OpenProblems.QEDM045Aux.horseshoe_coding Φ hΦ with
    ⟨ε, hε, h, hinbox, hsep⟩
  refine ⟨ε, hε, ?_⟩
  intro n
  let ext : (Fin n → Bool) → (ℕ → Bool) := fun w i =>
    if hi : i < n then w ⟨i, hi⟩ else false
  refine ⟨fun w => h (ext w), ?_, ?_⟩
  · intro w
    exact hinbox (ext w)
  · intro w w' hne
    have hdiff : ∃ i < n, ext w i ≠ ext w' i := by
      have hw : ∃ i : Fin n, w i ≠ w' i := by
        by_contra hcon
        push Not at hcon
        apply hne
        funext i
        exact hcon i
      rcases hw with ⟨i, hi⟩
      refine ⟨i.1, i.2, ?_⟩
      have hext : ext w i.1 = w i := by simp [ext, i.2]
      have hext' : ext w' i.1 = w' i := by simp [ext, i.2]
      rw [hext, hext']
      exact hi
    rcases hsep n (ext w) (ext w') hdiff with ⟨k, hklt, hksep⟩
    exact ⟨k, hklt, hksep⟩
