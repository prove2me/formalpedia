-- Prove2me | solution 1 for WassermanFaust.SignedGraph.cast_negCount_bypass
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:48.740128+00:00
-- url     : https://prove2.me/submissions/16363088-b88c-4b44-9008-4464cd04bd9d

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

section
open SimpleGraph

namespace WassermanFaust

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

variable {S}

lemma negCount_nil {u : V} : S.negCount (Walk.nil : S.graph.Walk u u) = 0 := rfl

lemma negCount_cons {u v w : V} (h : S.graph.Adj u v) (p : S.graph.Walk v w) :
    S.negCount (Walk.cons h p) = S.negCount p + if S.negative s(u, v) then 1 else 0 := by
  simp [negCount, List.countP_cons]

lemma cast_negCount_cons {u v w : V} (h : S.graph.Adj u v) (p : S.graph.Walk v w) :
    (S.negCount (Walk.cons h p) : ZMod 2) = S.sgn s(u, v) + S.negCount p := by
  rw [negCount_cons, sgn]; split_ifs <;> push_cast <;> ring

lemma negCount_append {u v w : V} (p : S.graph.Walk u v) (q : S.graph.Walk v w) :
    S.negCount (p.append q) = S.negCount p + S.negCount q := by
  simp [negCount, Walk.edges_append]

end SignedGraph

namespace SignedDigraph

variable {V : Type*} (D : SignedDigraph V)

variable {D}

end SignedDigraph

end WassermanFaust
end

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}
theorem solution (hS : S.IsBalanced) [DecidableEq V] {u v : V}
    (p : S.graph.Walk u v) : (S.negCount p.bypass : ZMod 2) = S.negCount p := by
  induction p with
  | nil => rfl
  | @cons u w v ha p ih =>
    simp only [Walk.bypass]
    split_ifs with hs
    · -- `u` reappears on the bypassed tail `p'`: split `p'` at `u`.
      set p' := p.bypass with hp'
      have hpath : p'.IsPath := Walk.bypass_isPath p
      have hsplit := Walk.take_spec p' hs
      have htake := hpath.takeUntil hs
      rw [cast_negCount_cons, ← ih, ← hsplit, negCount_append]
      push_cast
      -- the closed walk `u → w ⇝ u` is a cycle or a back-and-forth step, so it is positive
      suffices hc : S.sgn s(u, w) + (S.negCount (p'.takeUntil u hs) : ZMod 2) = 0 by
        rw [← add_assoc, hc, zero_add]
      generalize p'.takeUntil u hs = t at htake ⊢
      rcases t with _ | ⟨h', _ | ⟨h'', q⟩⟩
      · exact (ha.ne rfl).elim
      · rw [negCount_cons, negCount_nil, Sym2.eq_swap, sgn]
        split_ifs <;> decide
      · have hcyc : (Walk.cons ha (Walk.cons h' (Walk.cons h'' q))).IsCycle := by
          rw [Walk.isCycle_iff_isPath_tail_and_le_length]
          refine ⟨?_, by simp⟩
          simpa [Walk.tail_cons] using htake
        have := hS _ _ hcyc
        rw [IsPositive, ← ZMod.natCast_eq_zero_iff_even, cast_negCount_cons] at this
        exact this
    · rw [cast_negCount_cons, cast_negCount_cons, ih]
