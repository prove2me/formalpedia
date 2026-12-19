-- Prove2me | solution 1 for P06_IncidenceNiceTreeDPInvariant
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T23:44:53.479187+00:00
-- url     : https://prove2.me/submissions/22dc7c16-6509-4bbc-a662-6d1c137fa1e2

import Definitions.hex_51.hex_5e.Def_P06_IncidenceNiceTreeDP

/-! Contract theorem for the finite nice-tree incidence DP model. -/

namespace P06IncidenceNiceTreeDP

/-- The complete structural subtree certificate: exact semantics at every
selector assignment, common-selector joins, exact selector summation on
clause forget, and occurrence preservation on variable forget. -/
theorem solution
    {R : Type*} [CommRing R]
    {Clause Variable : Type*} [DecidableEq Clause]
    (x : Variable → R) :
    (∀ (t : NiceTree Clause Variable) (s : Clause → Bool),
      dpTable x t s = subtreeSemantics x t s) ∧
    (∀ (l r : NiceTree Clause Variable) (s : Clause → Bool),
      dpTable x (.join l r) s = dpTable x l s * dpTable x r s) ∧
    (∀ (c : Clause) (t : NiceTree Clause Variable) (s : Clause → Bool),
      dpTable x (.forgetClause c t) s =
        dpTable x t (Function.update s c false) +
          dpTable x t (Function.update s c true)) ∧
    (∀ (v : Variable) (t : NiceTree Clause Variable),
      edgeList (.forgetVariable v t) = edgeList t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t s
    exact subtree_table_invariant x t s
  · intro l r s
    exact join_uses_common_selector x l r s
  · intro c t s
    exact clause_forget_sum_semantics x c t s
  · intro v t
    exact variable_forget_preserves_occurrences v t

end P06IncidenceNiceTreeDP

/-- Required root symbol, deliberately named globally for the publisher. -/
theorem _root_.solution
    {R : Type*} [CommRing R]
    {Clause Variable : Type*} [DecidableEq Clause]
    (x : Variable → R) :
    (∀ (t : P06IncidenceNiceTreeDP.NiceTree Clause Variable)
      (s : Clause → Bool),
      P06IncidenceNiceTreeDP.dpTable x t s =
        P06IncidenceNiceTreeDP.subtreeSemantics x t s) ∧
    (∀ (l r : P06IncidenceNiceTreeDP.NiceTree Clause Variable)
      (s : Clause → Bool),
      P06IncidenceNiceTreeDP.dpTable x (.join l r) s =
        P06IncidenceNiceTreeDP.dpTable x l s *
          P06IncidenceNiceTreeDP.dpTable x r s) ∧
    (∀ (c : Clause) (t : P06IncidenceNiceTreeDP.NiceTree Clause Variable)
      (s : Clause → Bool),
      P06IncidenceNiceTreeDP.dpTable x (.forgetClause c t) s =
        P06IncidenceNiceTreeDP.dpTable x t (Function.update s c false) +
          P06IncidenceNiceTreeDP.dpTable x t (Function.update s c true)) ∧
    (∀ (v : Variable) (t : P06IncidenceNiceTreeDP.NiceTree Clause Variable),
      P06IncidenceNiceTreeDP.edgeList (.forgetVariable v t) =
        P06IncidenceNiceTreeDP.edgeList t) := by
  exact P06IncidenceNiceTreeDP.solution x

#print axioms _root_.solution
