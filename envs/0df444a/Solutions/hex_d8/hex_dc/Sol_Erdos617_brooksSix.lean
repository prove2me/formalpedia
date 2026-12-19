-- Prove2me | solution 1 for Erdos617.brooksSix
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:47:13.876782+00:00
-- url     : https://prove2.me/submissions/85552e16-1971-4591-aef9-8bfe4a940272

import Mathlib
import Definitions.hex_31.hex_57.Def_E617_Main
import Theorems.hex_d1.hex_c4.Thm_SimpleGraph_brooks_strong_ind
import Theorems.hex_5b.hex_f1.Thm_SimpleGraph_exists_isNIndepSet_of_colorable

section
open scoped Finset

namespace SimpleGraph

section EarlierNeighbors

variable {V W : Type*}

end EarlierNeighbors

section SubgraphDegeneracy

variable {V W : Type*}

end SubgraphDegeneracy

section Greedy

variable {V : Type*}

end Greedy

section Helpers

variable {V : Type*}

end Helpers

section NonRegular

variable {V : Type*}

end NonRegular

section Brooks

variable {V : Type*}

/-- **Brooks' Theorem**: Every finite simple graph with `∀ v, G.degree v ≤ k` (`3 ≤ k`) that
contains no `(k + 1)`-clique is `k`-colorable. -/
theorem colorable_of_forall_degree_le_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k :=
  brooks_strong_ind hk (Fintype.card V) G rfl hdeg hclique

end Brooks

section IndepBound

variable {V : Type*}

end IndepBound

end SimpleGraph
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
theorem solution : BrooksSix := by
  intro G _ hfree hdeg
  have hcol : G.Colorable 6 :=
    SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree (by norm_num) hdeg hfree
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_of_colorable (n := 7) hcol (by simp)
  exact ⟨s, hs.card_eq, hs.isIndepSet⟩
