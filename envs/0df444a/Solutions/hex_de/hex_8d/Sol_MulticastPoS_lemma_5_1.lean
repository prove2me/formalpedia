-- Prove2me | solution 1 for MulticastPoS.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:08:57.230451+00:00
-- url     : https://prove2.me/submissions/257fb0d8-ccd4-45c3-a740-1340f099f18d

import Mathlib
import Definitions.hex_2d.hex_b0.Def_MulticastPoS_pathStrategies
import Definitions.hex_d3.hex_4c.Def_MulticastPoS_walkCount
import Definitions.hex_42.hex_98.Def_CongestionPoA_AsymSum_Model

open CongestionPoA.AsymSum MulticastPoS
set_option autoImplicit false

theorem solution {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) (t : V) (s m : ι → V)
    (L : ∀ i, G.Walk (s i) (m i)) (D : ∀ i, G.Walk (m i) t) :
    (∃ R : ι → Finset (Sym2 V), (∀ i, R i ∈ pathStrategies G t s i) ∧
      ∀ i, R i ⊆ ((L i).edges ++ (D i).edges).toFinset) ∧
    (∀ R : ι → Finset (Sym2 V), (∀ i, R i ⊆ ((L i).edges ++ (D i).edges).toFinset) →
      ∀ f, load R f ≤ walkCount L f + walkCount D f) := by
  classical
  constructor
  · refine ⟨fun i => ((L i).append (D i)).bypass.edges.toFinset, ?_, ?_⟩
    · intro i
      simp only [pathStrategies, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact ⟨((L i).append (D i)).bypass,
        ((L i).append (D i)).bypass_isPath, rfl⟩
    · intro i f hf
      apply List.mem_toFinset.mpr
      have hmem := ((L i).append (D i)).edges_bypass_subset_edges
        (List.mem_toFinset.mp hf)
      simpa only [SimpleGraph.Walk.edges_append] using hmem
  · intro R hR f
    unfold load walkCount
    calc
      (Finset.univ.filter (fun i => f ∈ R i)).card ≤
          ((Finset.univ.filter (fun i => f ∈ (L i).edges)) ∪
            (Finset.univ.filter (fun i => f ∈ (D i).edges))).card := by
        apply Finset.card_le_card
        intro i hi
        have hmem := List.mem_append.mp
          (List.mem_toFinset.mp (hR i (Finset.mem_filter.mp hi).2))
        rcases hmem with hL | hD
        · exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hL⟩))
        · exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hD⟩))
      _ ≤ (Finset.univ.filter (fun i => f ∈ (L i).edges)).card +
          (Finset.univ.filter (fun i => f ∈ (D i).edges)).card :=
        Finset.card_union_le _ _
