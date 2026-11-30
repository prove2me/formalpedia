-- Prove2me | solution 1 for Montgomery.card_nonzero_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:22:32.272741+00:00
-- url     : https://prove2.me/submissions/f049cc08-dc1f-4736-a98d-76a9e23874b3

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {v : V} {z z' : V → ℝ} (hR : ∀ u, z' u = 0 ∨ 0 < z' u * z u) {us : V}
    (hus : G.Adj v us) (hz : z us ≠ 0) (hz' : z' us = 0) :
    #{u ∈ G.neighborFinset v | z' u ≠ 0} < #{u ∈ G.neighborFinset v | z u ≠ 0} := by
  have hsub : ({u ∈ G.neighborFinset v | z' u ≠ 0} : Finset V) ⊆
      {u ∈ G.neighborFinset v | z u ≠ 0} := by
    intro u hu
    rw [mem_filter] at hu ⊢
    refine ⟨hu.1, fun h => ?_⟩
    rcases hR u with h0 | h1
    · exact hu.2 h0
    · rw [h, mul_zero] at h1
      exact lt_irrefl 0 h1
  apply card_lt_card
  rw [ssubset_iff_of_subset hsub]
  exact ⟨us, mem_filter.2 ⟨by simpa using hus, hz⟩, fun h => (mem_filter.1 h).2 hz'⟩
end Montgomery
