-- Prove2me | solution 1 for PvsNP.rows_separated_of_far_from_duplicates
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T02:33:28.403682+00:00
-- url     : https://prove2.me/submissions/7035afa7-661c-47d5-9f3e-de42d52bf590

import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Basic

set_option autoImplicit false

theorem solution {Block Offset Symbol : Type}
    [Fintype Block] [DecidableEq Block] [Fintype Offset] [DecidableEq Symbol]
    (labels : Block → Offset → Symbol) (comparison : (Block × Offset → Symbol) → Prop)
    (distance : ℕ)
    (duplicates : ∀ y : Block × Offset → Symbol, ∀ i j : Block, i ≠ j →
      (∀ h, y (i, h) = y (j, h)) → comparison y)
    (far : ∀ y, comparison y → distance ≤ hammingDist (fun t => labels t.1 t.2) y)
    (i j : Block) (different : i ≠ j) :
    distance ≤ hammingDist (labels i) (labels j) := by
  classical
  let copied : Block × Offset → Symbol := fun t =>
    if t.1 = i then labels j t.2 else labels t.1 t.2
  have equalRows (h : Offset) : copied (i, h) = copied (j, h) := by
    simp [copied]
  have distEq : hammingDist (fun t => labels t.1 t.2) copied =
      hammingDist (labels i) (labels j) := by
    unfold hammingDist
    refine Finset.card_bij' (fun t _ => t.2) (fun h _ => (i, h)) ?_ ?_ ?_ ?_
    · rintro ⟨b, h⟩ mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at mem ⊢
      by_cases hb : b = i
      · subst b
        simpa [copied] using mem
      · exact False.elim (mem (by simp [copied, hb]))
    · intro h mem
      simpa [Finset.mem_filter, copied] using mem
    · rintro ⟨b, h⟩ mem
      have hb : b = i := by
        by_contra notEqual
        exact (Finset.mem_filter.mp mem).2 (by simp [copied, notEqual])
      subst b
      rfl
    · intro h _
      rfl
  rw [← distEq]
  exact far copied (duplicates copied i j different equalRows)

#print axioms solution
