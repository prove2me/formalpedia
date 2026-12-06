-- Prove2me | solution 1 for LabelConnected.Treewidth.tgraph_pretest
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T20:57:14.200213+00:00
-- url     : https://prove2.me/submissions/db7669dd-3e75-4bba-97b1-159ceaa69616

import Definitions.hex_15.hex_a4.Def_LabelConnected_Treewidth_Multigraph
import Definitions.hex_d9.hex_8f.Def_LabelConnected_Treewidth_Witnesses

open Classical

open LabelConnected.Treewidth

namespace LCTgraph

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

theorem adj_iff (ends : E → Fin n × Fin n) (S : Finset E) (u w : Fin n) :
    (adjGraph ends (S : Set E)).Adj u w ↔
      u ≠ w ∧ ((∃ e ∈ S, ends e = (u, w)) ∨ ∃ e ∈ S, ends e = (w, u)) := by
  unfold adjGraph
  rw [SimpleGraph.fromRel_adj]
  simp

/-- Reachability transfers along a graph whose edges are reachable in another. -/
theorem reach_of_adj_reach {G H : SimpleGraph (Fin n)}
    (h : ∀ u w, G.Adj u w → H.Reachable u w) {a b : Fin n} (hab : G.Reachable a b) :
    H.Reachable a b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- Two vertices joined by an edge of `S` are reachable in `(V, S)`. -/
theorem reach_of_joins (ends : E → Fin n × Fin n) (S : Finset E) {f : E} (hf : f ∈ S)
    {u w : Fin n} (hj : Joins ends f u w) : (adjGraph ends (S : Set E)).Reachable u w := by
  by_cases huw : u = w
  · subst huw; exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    rw [adj_iff]
    rcases hj with h | h
    · exact ⟨huw, Or.inl ⟨f, hf, h⟩⟩
    · exact ⟨huw, Or.inr ⟨f, hf, h⟩⟩

/-- Removing one edge of a cycle keeps connectivity. -/
theorem connected_erase_cycle_edge (ends : E → Fin n × Fin n) (T : Finset E) (c : Cycle ends)
    (hc : c.edgeSet ⊆ T) (hT : SpansConnected ends T) :
    SpansConnected ends (T.erase (c.edge ⟨0, c.len_pos⟩)) := by
  set e := c.edge ⟨0, c.len_pos⟩ with he
  set G' := adjGraph ends ((T.erase e : Finset E) : Set E)
  have hmem : ∀ i, c.edge i ∈ T := fun i => hc (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  -- walk around the cycle from vertex `1` to vertex `k`
  have walk : ∀ k, 1 ≤ k → k ≤ c.len →
      G'.Reachable (c.vertAt 1) (c.vertAt k) := by
    intro k hk1 hkl
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0; exact SimpleGraph.Reachable.refl _
      · have ih' := ih hk0 (by omega)
        have hklt : k < c.len := by omega
        have hne : c.edge ⟨k, hklt⟩ ≠ e := by
          intro h
          have := c.edge_inj h
          simp at this
          omega
        have hj := c.joins ⟨k, hklt⟩
        have hin : c.edge ⟨k, hklt⟩ ∈ T.erase e := Finset.mem_erase.2 ⟨hne, hmem _⟩
        have hr := reach_of_joins ends (T.erase e) hin hj
        refine ih'.trans ?_
        have h1 : c.vertAt k = c.vert ⟨k, hklt⟩ := by
          unfold Cycle.vertAt; congr 1; ext; simp [Nat.mod_eq_of_lt hklt]
        have h2 : c.vertAt (k + 1) = c.vert ⟨(k + 1) % c.len, Nat.mod_lt _ c.len_pos⟩ := rfl
        rw [h1, h2]
        exact hr
  have hcyc : G'.Reachable (c.vert ⟨0, c.len_pos⟩)
      (c.vert ⟨(0 + 1) % c.len, Nat.mod_lt _ c.len_pos⟩) := by
    have := walk c.len c.len_pos (le_refl _)
    have h1 : c.vertAt c.len = c.vert ⟨0, c.len_pos⟩ := by
      unfold Cycle.vertAt; congr 1; ext; simp
    have h2 : c.vertAt 1 = c.vert ⟨(0 + 1) % c.len, Nat.mod_lt _ c.len_pos⟩ := rfl
    rw [h1, h2] at this
    exact this.symm
  -- every adjacency of `(V, T)` is reachable in `(V, T \ {e})`
  have hadj : ∀ u w, (adjGraph ends (T : Set E)).Adj u w → G'.Reachable u w := by
    intro u w h
    rw [adj_iff] at h
    obtain ⟨huw, hex⟩ := h
    have key : ∀ f ∈ T, ∀ a b, ends f = (a, b) → G'.Reachable a b := by
      intro f hf a b hab
      by_cases hfe : f = e
      · have hj := c.joins ⟨0, c.len_pos⟩
        rw [← he, ← hfe] at hj
        rcases hj with h' | h'
        · rw [hab] at h'
          simp only [Prod.mk.injEq] at h'
          rw [h'.1, h'.2]; exact hcyc
        · rw [hab] at h'
          simp only [Prod.mk.injEq] at h'
          rw [h'.1, h'.2]; exact hcyc.symm
      · exact reach_of_joins ends (T.erase e) (Finset.mem_erase.2 ⟨hfe, hf⟩) (Or.inl hab)
    rcases hex with ⟨f, hf, hab⟩ | ⟨f, hf, hab⟩
    · exact key f hf u w hab
    · exact (key f hf w u hab).symm
  intro a b
  exact reach_of_adj_reach hadj (hT a b)

/-- Every connected edge set contains a spanning tree. -/
theorem exists_spanningTree (ends : E → Fin n × Fin n) (S : Finset E) (hS : SpansConnected ends S) :
    ∃ T ⊆ S, IsSpanningTree ends T := by
  have hne : (S.powerset.filter (SpansConnected ends)).Nonempty :=
    ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset_self S, hS⟩⟩
  obtain ⟨T, hT, hmin⟩ := (S.powerset.filter (SpansConnected ends)).exists_min_image Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  refine ⟨T, hT.1, ?_, hT.2⟩
  intro c hc
  have hcon := connected_erase_cycle_edge ends T c hc hT.2
  have hlt : (T.erase (c.edge ⟨0, c.len_pos⟩)).card < T.card :=
    Finset.card_erase_lt_of_mem (hc (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have := hmin _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
    ((Finset.erase_subset _ _).trans hT.1), hcon⟩)
  omega

end LCTgraph

open LCTgraph in
theorem solution {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (ends : E → Fin n × Fin n) :
    (IsTGraph ends ↔
      ∃ E₁ E₂ : Finset E, (E₁ ∩ E₂).card ≤ 1 ∧ SpansConnected ends E₁ ∧ SpansConnected ends E₂) ∧
    ∀ E₁ E₂ T₁ T₂ : Finset E, (E₁ ∩ E₂).card ≤ 1 → SpansConnected ends E₁ →
      SpansConnected ends E₂ → T₁ ⊆ E₁ → T₂ ⊆ E₂ → IsSpanningTree ends T₁ →
      IsSpanningTree ends T₂ → IsTWitness ends T₁ T₂ := by
  have hwit : ∀ E₁ E₂ T₁ T₂ : Finset E, (E₁ ∩ E₂).card ≤ 1 → T₁ ⊆ E₁ → T₂ ⊆ E₂ →
      IsSpanningTree ends T₁ → IsSpanningTree ends T₂ → IsTWitness ends T₁ T₂ := by
    intro E₁ E₂ T₁ T₂ h h1 h2 hT1 hT2
    exact ⟨hT1, hT2, (Finset.card_le_card (Finset.inter_subset_inter h1 h2)).trans h⟩
  refine ⟨⟨?_, ?_⟩, fun E₁ E₂ T₁ T₂ h _ _ h1 h2 hT1 hT2 => hwit E₁ E₂ T₁ T₂ h h1 h2 hT1 hT2⟩
  · rintro ⟨T₁, T₂, hT1, hT2, h⟩
    exact ⟨T₁, T₂, h, hT1.2, hT2.2⟩
  · rintro ⟨E₁, E₂, h, hc1, hc2⟩
    obtain ⟨T₁, h1, hT1⟩ := exists_spanningTree ends E₁ hc1
    obtain ⟨T₂, h2, hT2⟩ := exists_spanningTree ends E₂ hc2
    exact ⟨T₁, T₂, hwit E₁ E₂ T₁ T₂ h h1 h2 hT1 hT2⟩
