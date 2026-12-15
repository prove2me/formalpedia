-- Prove2me | solution 1 for Erdos111Bridge.bipartiteDistance_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:02:37.979649+00:00
-- url     : https://prove2.me/submissions/3459eb58-d869-43c6-979e-73e778fe25c3

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge
import Theorems.hex_1f.hex_b2.Thm_Erdos111Bridge_finite_edgeSet_induce

universe u

section
open Filter Cardinal SimpleGraph Set
open scoped Cardinal


namespace FC

end FC

namespace Plasma

end Plasma

namespace Erdos111Bridge

open Plasma FC

variable {V : Type*} {G : SimpleGraph V}

/-- The empty graph is bipartite. -/
theorem bot_isBipartite {W : Type*} : (⊥ : SimpleGraph W).IsBipartite :=
  ⟨Coloring.mk (fun _ => 0) (by simp)⟩

end Erdos111Bridge

namespace Erdos111Bridge

open Plasma FC

end Erdos111Bridge
end

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Erdos111Bridge
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}
theorem solution (S : Set V) (hS : S.Finite) :
    bipartiteDistance (G.induce S) ≤ bipartizationNumber ((⊤ : G.Subgraph).induce S) := by
  set H := (⊤ : G.Subgraph).induce S
  have hne : {k : ℕ | ∃ D ⊆ H.edgeSet, D.ncard = k ∧ (H.deleteEdges D).coe.IsBipartite}.Nonempty
  · refine ⟨_, H.edgeSet, subset_rfl, rfl, Colorable.mono_left ?_ bot_isBipartite⟩
    intro a b hab
    simp only [Subgraph.coe_adj, Subgraph.deleteEdges_adj] at hab
    exact hab.2 hab.1
  refine le_csInf hne ?_
  rintro k ⟨D, hDsub, rfl, hbip⟩
  -- the bipartite graph on `S` left after deleting `D`
  let H' : SimpleGraph S := (H.deleteEdges D).coe
  have hH'le : H' ≤ G.induce S := fun a b hab => by
    have h1 : (H.deleteEdges D).Adj a.1 b.1 := hab
    have : G.Adj a.1 b.1 := (H.deleteEdges D).adj_sub h1
    simpa using this
  have hDfin : D.Finite := (finite_edgeSet_induce S hS).subset hDsub
  calc bipartiteDistance (G.induce S)
      ≤ ((G.induce S).edgeSet \ H'.edgeSet).ncard := Nat.sInf_le ⟨H', hH'le, hbip, rfl⟩
    _ ≤ D.ncard := by
      refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) ?_
        (Sym2.map.injective Subtype.val_injective).injOn hDfin
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hab, hnot⟩ := he
        have hab' : (G.induce S).Adj a b := hab
        have hH : H.Adj a b := ⟨a.2, b.2, hab'⟩
        by_contra hD
        exact hnot (show H'.Adj a b from ⟨hH, hD⟩)
