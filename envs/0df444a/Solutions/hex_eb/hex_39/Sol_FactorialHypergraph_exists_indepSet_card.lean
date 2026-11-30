-- Prove2me | solution 1 for FactorialHypergraph.exists_indepSet_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:23.158513+00:00
-- url     : https://prove2.me/submissions/839283a3-7a71-478d-84b0-391cce804b8f

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Theorems.hex_12.hex_3f.Thm_FactorialHypergraph_exists_indepSet_weight

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
namespace FactorialHypergraph
theorem _root_.solution (G : SimpleGraph α) [DecidableRel G.Adj] (D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ D) :
    ∃ s : Finset α, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) ∧
      (Fintype.card α : ℝ) ≤ (D + 1) * s.card := by
  obtain ⟨s, hs, hsum⟩ := exists_indepSet_weight G D hdeg (fun _ => (1 : ℝ))
  refine ⟨s, hs, ?_⟩
  simpa using hsum
end FactorialHypergraph
