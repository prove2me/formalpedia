-- Prove2me | solution 1 for WeylPolyhedra.Polyhedron.Supplement.sigma_inner_point
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:19.456324+00:00
-- url     : https://prove2.me/submissions/f9372943-d063-49c6-b377-530248de1c95

import Mathlib
import Definitions.hex_3c.hex_c5.Def_WeylPolyhedra_Shared_NonDegenerate
import Definitions.hex_c6.hex_fe.Def_WeylPolyhedra_Polyhedron_Duality

open WeylPolyhedra
open WeylPolyhedra.Polyhedron

/-- Weyl (1935), §3 III, pp. 299–300 (remark after Satz 9): under the hypotheses of Satz 9 —
`S ⊆ ℝⁿ` finite and non-degenerate, and `(S)` containing an inner point `ξ⁰`
(`a ⬝ᵥ ξ⁰ > 0` for every `a ∈ S`) — the region `(Σ)` of the dual system also has inner points:
the centre `a + b + ⋯` of `S` satisfies every inequality of `Σ` strictly. -/
theorem solution {n : ℕ} (S : Finset (Fin n → ℝ)) (hS : Shared.NonDegenerate S)
    (hint : ∃ ξ₀ : Fin n → ℝ, ∀ a ∈ S, 0 < a ⬝ᵥ ξ₀) :
    ∀ α : Fin n → ℝ, IsExtremeSolution S α → 0 < α ⬝ᵥ ∑ s ∈ S, s := by
      intro α hα
      obtain ⟨hreg, hne, -⟩ := hα
      have hsum : α ⬝ᵥ ∑ s ∈ S, s = ∑ s ∈ S, α ⬝ᵥ s := by
        simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hsum]
      have hnn : ∀ s ∈ S, 0 ≤ α ⬝ᵥ s := fun s hs => by
        rw [dotProduct_comm]; exact hreg s hs
      rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hne
        apply hS
        intro s hs
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h.symm s hs
