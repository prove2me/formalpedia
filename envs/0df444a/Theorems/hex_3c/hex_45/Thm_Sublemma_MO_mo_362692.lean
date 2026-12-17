-- Prove2me | Theorems.hex_3c.hex_45.Thm_Sublemma_MO_mo_362692
-- name    : Sublemma.MO.mo_362692
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:44.319862+00:00
-- url     : https://prove2.me/theorems/3c45630c-f8d1-5465-a59d-db595b82c1f0
-- title:
--   MathOverflow 362692: Extending submodular functions from a sublattice
-- statement:
--   # MathOverflow 362692: Extending submodular functions from a sublattice
--
--   Source: https://mathoverflow.net/questions/362692
--   Credit: @YevhenDiachenko0
--
--   Let `L = 2^E` be the Boolean lattice of subsets of a finite set `E`, and let `M` be a sublattice of
--   `L` with the same `0`, `1`, meet and join (so `M` contains the empty set and `E` and is closed under
--   intersection and union). A function `f` from a lattice to the natural numbers is submodular if
--   `f a + f b ≥ f (a ∧ b) + f (a ∨ b)`, isotone if `a ≤ b` implies `f a ≤ f b`, and 1-continuous if
--   `f b - f a ∈ {0, 1}` whenever `b` covers `a` in that lattice.
--
--   Question 2 of the post (the one the asker singles out): if `g` is a 1-continuous isotone
--   submodular function on `M`, does there exist a 1-continuous isotone submodular extension of `g`
--   to `L`? `main` states that the answer is yes.
--
--   Conventions: subsets of `E` are `Finset E`; `g` is given as a function on all of `Finset E`, and
--   only its values on `M` are constrained and used; `b` covers `a` in `M` means `a ⊂ b` with no
--   `c ∈ M` strictly between, and in `L` it means `a ⊂ b` with no subset strictly between (that is,
--   `b` has exactly one more element); `f b - f a ∈ {0, 1}` is written `f b = f a ∨ f b = f a + 1`.
--   Question 3 of the post (how far this generalizes) is open-ended and is not formalized.
-- source:
--   https://mathoverflow.net/questions/362692

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_362692 : ∀ (E : Type*) [Fintype E] [DecidableEq E] (M : Set (Finset E)) (g : Finset E → ℕ),
    (∅ : Finset E) ∈ M → (Finset.univ : Finset E) ∈ M →
    (∀ a ∈ M, ∀ b ∈ M, a ∩ b ∈ M ∧ a ∪ b ∈ M) →
    (∀ a ∈ M, ∀ b ∈ M, g (a ∩ b) + g (a ∪ b) ≤ g a + g b) →
    (∀ a ∈ M, ∀ b ∈ M, a ⊆ b → g a ≤ g b) →
    (∀ a ∈ M, ∀ b ∈ M, a ⊂ b → (¬ ∃ c ∈ M, a ⊂ c ∧ c ⊂ b) → (g b = g a ∨ g b = g a + 1)) →
    ∃ f : Finset E → ℕ,
      (∀ a ∈ M, f a = g a) ∧
      (∀ a b : Finset E, f (a ∩ b) + f (a ∪ b) ≤ f a + f b) ∧
      (∀ a b : Finset E, a ⊆ b → f a ≤ f b) ∧
      (∀ a b : Finset E, a ⊂ b → (¬ ∃ c : Finset E, a ⊂ c ∧ c ⊂ b) →
        (f b = f a ∨ f b = f a + 1)) := by sorry
end Sublemma.MO
