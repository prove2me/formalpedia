-- Prove2me | solution 1 for SimpleGraph.exists_cherry_caseA
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:43:34.971108+00:00
-- url     : https://prove2.me/submissions/8abe59da-b1f2-4631-a42c-3434dc8c4002

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks
import Theorems.hex_07.hex_ed.Thm_SimpleGraph_IsSubgraphDegenerate_of_hom_injective

section
open scoped Finset

namespace SimpleGraph

section EarlierNeighbors

variable {V W : Type*}

end EarlierNeighbors

section SubgraphDegeneracy

variable {V W : Type*}

/-- Induced embeddings preserve `SimpleGraph.IsSubgraphDegenerate` contravariantly. -/
theorem IsSubgraphDegenerate.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (f : H ↪g G) : H.IsSubgraphDegenerate d :=
  h.of_hom_injective f.toHom f.injective

/-- Every induced subgraph of a `d`-subgraph-degenerate graph is `d`-subgraph-degenerate. -/
theorem IsSubgraphDegenerate.induce {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (T : Set V) : (G.induce T).IsSubgraphDegenerate d :=
  h.of_embedding (Embedding.induce T)

end SubgraphDegeneracy

section Greedy

variable {V : Type*}

end Greedy

section Helpers

variable {V : Type*}

lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

end Helpers

section NonRegular

variable {V : Type*}

end NonRegular

section Brooks

variable {V : Type*}

end Brooks

section IndepBound

variable {V : Type*}

end IndepBound

end SimpleGraph
end

open scoped Finset
open SimpleGraph
variable {V : Type*}
theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hconn : G.Connected) (hreg : ∀ v, G.degree v = k)
    (hclique : G.CliqueFree (k + 1)) {u : V}
    (hH2 : ∀ w : ({u}ᶜ : Set V), ((G.induce ({u}ᶜ : Set V)).induce ({w}ᶜ)).Connected) :
    ∃ r x y : V, G.Adj r x ∧ G.Adj r y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by
  classical
  have hex_nadj : ∃ w : V, w ≠ u ∧ ¬ G.Adj u w := by
    by_contra hall; push Not at hall
    have hcard : Fintype.card V = k + 1 := by
      have hsub : Finset.univ.erase u = G.neighborFinset u := by
        ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
        exact ⟨fun h ↦ hall w h, fun h ↦ h.ne'⟩
      have hc := congrArg Finset.card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        card_neighborFinset_eq_degree, hreg u] at hc
      have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    refine hclique Finset.univ ⟨fun a _ b _ hab ↦ ?_, by rw [Finset.card_univ, hcard]⟩
    have hfull : G.neighborFinset a = Finset.univ.erase a :=
      Finset.eq_of_subset_of_card_le
        (fun z hz ↦ Finset.mem_erase.mpr
          ⟨((mem_neighborFinset G a z).mp hz).ne', Finset.mem_univ z⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          card_neighborFinset_eq_degree, hreg a, hcard]; omega)
    exact (mem_neighborFinset G a b).mp
      (hfull.symm ▸ Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  obtain ⟨w₀, hw₀_ne, hw₀_nadj⟩ := hex_nadj
  let A : Set V := insert u (G.neighborSet u)
  obtain ⟨p⟩ := hconn u w₀
  obtain ⟨r, hrA, w, hwA, hrw⟩ := exists_adj_mem_notMem_of_walk (S := A) p (Set.mem_insert u _)
    (by simp only [A, Set.mem_insert_iff, mem_neighborSet, not_or]; exact ⟨hw₀_ne, hw₀_nadj⟩)
  have hwu : w ≠ u := fun h ↦ hwA (h ▸ Set.mem_insert u _)
  have huw_nadj : ¬ G.Adj u w := fun h ↦ hwA (Set.mem_insert_of_mem u h)
  have hur : G.Adj u r := hrA.elim (fun h ↦ (huw_nadj (h ▸ hrw)).elim) id
  refine ⟨r, u, w, hur.symm, hrw, hwu.symm, huw_nadj, ?_⟩
  let iso : ((G.induce ({u}ᶜ : Set V)).induce ({(⟨w, hwu⟩ : ({u}ᶜ : Set V))}ᶜ)) ≃g
      G.induce ({u, w}ᶜ : Set V) :=
    { toFun := fun a ↦ ⟨a.1.1, by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨a.1.2, fun h ↦ a.2 (Subtype.ext h)⟩⟩
      invFun := fun a ↦ ⟨⟨a.1, fun h ↦ a.2 (Set.mem_insert_iff.mpr (Or.inl h))⟩,
        fun h ↦ a.2 (Set.mem_insert_iff.mpr (Or.inr (congrArg Subtype.val h)))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact iso.connected_iff.mp (hH2 ⟨w, hwu⟩)
