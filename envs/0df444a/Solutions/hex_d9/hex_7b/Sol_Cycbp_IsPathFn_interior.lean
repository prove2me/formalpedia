-- Prove2me | solution 1 for Cycbp.IsPathFn.interior
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:24:23.258756+00:00
-- url     : https://prove2.me/submissions/cd406c5b-ae1a-4796-a8c4-365f0c1bf51f

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp.IsPathFn
end Cycbp.IsPathFn
open Cycbp
open SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V}

open Cycbp.IsPathFn in
/-- The path-neighbours of an inner vertex are two distinct neighbours of it: if all neighbours of
`f i` lie in `{a, b}`, then `{f (i-1), f (i+1)} = {a, b}`. -/
theorem solution {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) {i : ℕ}
    (hi0 : 0 < i) (hik : i + 1 < k) {a b : V} (hN : ∀ w, G.Adj (f i) w → w = a ∨ w = b) :
    (f (i - 1) = a ∧ f (i + 1) = b) ∨ (f (i - 1) = b ∧ f (i + 1) = a) := by
  have h1 : G.Adj (f i) (f (i - 1)) := by
    have := h.adj (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at this
    exact this.symm
  have h2 := h.adj i hik
  have hne : f (i - 1) ≠ f (i + 1) := fun e => by
    have := h.inj _ _ (by omega) hik e
    omega
  rcases hN _ h1 with e1 | e1 <;> rcases hN _ h2 with e2 | e2
  · exact absurd (e1.trans e2.symm) hne
  · exact Or.inl ⟨e1, e2⟩
  · exact Or.inr ⟨e1, e2⟩
  · exact absurd (e1.trans e2.symm) hne
