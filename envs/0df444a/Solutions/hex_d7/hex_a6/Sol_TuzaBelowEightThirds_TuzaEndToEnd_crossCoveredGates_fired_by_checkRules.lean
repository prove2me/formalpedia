-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.crossCoveredGates_fired_by_checkRules
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:04.951357+00:00
-- url     : https://prove2.me/submissions/4dbd1244-a4a7-4786-a6a3-ca11fdde2d65

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {e : Sym2 V} (he : e ∈ crossCoveredGates lt) {c : V → Bool}
    (hcr : isCross c e = true) :
    e ∈ firedEdges (checkRules lt) c := by
  classical
  unfold crossCoveredGates at he
  rw [Finset.mem_biUnion] at he
  obtain ⟨g, hg_f, he_g⟩ := he
  have hg_fil := List.mem_filter.mp (List.mem_toFinset.mp hg_f)
  have hg_mem : g ∈ greedyGroups lt := hg_fil.1
  have hge4 : 4 ≤ g.sources.card := decide_eq_true_eq.mp hg_fil.2
  obtain ⟨i, hi, hg_eq⟩ := List.getElem_of_mem hg_mem
  let idx : Fin (greedyGroups lt).length := ⟨i, hi⟩
  have hidx_mem : idx ∈ List.finRange (greedyGroups lt).length := List.mem_finRange idx
  have hnot1 : ¬ ((greedyGroups lt)[idx.1].sources.card = 1) := by
    change ¬ ((greedyGroups lt)[i].sources.card = 1); rw [hg_eq]; omega
  -- Helper: any rule firing e inside groupRules lt idx fires e in checkRules lt
  have hmem_check : ∀ r ∈ groupRules lt idx, r.fires c = true → r.edge = e →
      e ∈ firedEdges (checkRules lt) c := by
    intro r hr hrf hre
    refine mem_firedEdges_iff.mpr ⟨r, ?_, hrf, hre⟩
    rw [checkRules, List.mem_append]
    right
    exact List.mem_flatten.mpr ⟨groupRules lt idx,
      List.mem_map.mpr ⟨idx, hidx_mem, rfl⟩, hr⟩
  rw [Finset.mem_union] at he_g
  rcases he_g with h1 | h2
  · obtain ⟨q, hqu, heq⟩ := Finset.mem_biUnion.mp h1
    refine hmem_check (crossGateRule e) ?_ hcr rfl
    unfold groupRules
    simp only [hnot1, ↓reduceIte, List.mem_append]
    left; left
    refine List.mem_flatten.mpr ⟨bothGatesCrossRules lt q, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (by change q ∈ unselectedSet (greedyGroups lt)[i]; rw [hg_eq]; exact hqu), rfl⟩
    · exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heq, rfl⟩
  · obtain ⟨q, hqf, heq⟩ := Finset.mem_biUnion.mp h2
    have hq_sel : q ∈ selectedSet (greedyGroups lt)[idx.1] := by
      change q ∈ selectedSet (greedyGroups lt)[i]; rw [hg_eq]; exact (Finset.mem_filter.mp hqf).1
    have hq_np : ¬ IsPrivateSource lt q := (Finset.mem_filter.mp hqf).2
    let qSub : { q : Finset V // q ∈ selectedSet (greedyGroups lt)[idx.1] } := ⟨q, hq_sel⟩
    have hge4' : 4 ≤ (greedyGroups lt)[idx.1].sources.card := by
      change 4 ≤ (greedyGroups lt)[i].sources.card; rw [hg_eq]; exact hge4
    have hqg : q ∈ (greedyGroups lt)[idx.1].sources := selectedSet_subset _ hq_sel
    have hqs : q ∈ singleSources lt :=
      (greedyGroups_spec lt).union_eq ▸ mem_groupUnion_iff.mpr ⟨_, List.getElem_mem idx.2, hqg⟩
    have hc : (greedyGroups lt)[idx.1].center ∈ singleSides lt q :=
      (greedyGroups_spec lt).center_mem_each _ (List.getElem_mem idx.2) q hqg
    have hcards := central_noncentral_cards hqs hc
    have he_eq : uniqElem hcards.2.2.2.1 = e := by
      obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcards.2.2.2.1
      have hm1 : uniqElem hcards.2.2.2.1 = e0 := uniqElem_eq hcards.2.2.2.1 he0
      have hm2 : e ∈ noncentralGateSet lt (greedyGroups lt)[idx.1].center q := by
        change e ∈ noncentralGateSet lt (greedyGroups lt)[i].center q; rw [hg_eq]; exact heq
      rw [he0, Finset.mem_singleton] at hm2
      exact hm1.trans hm2.symm
    have hrule_eq : ncOrPrivRuleFor lt idx qSub = crossGateRule e := by
      unfold ncOrPrivRuleFor
      simp only [qSub, hq_np, ↓reduceDIte, hge4', ↓reduceIte, he_eq]
    refine hmem_check (ncOrPrivRuleFor lt idx qSub) ?_ (by rw [hrule_eq]; exact hcr)
      (by rw [hrule_eq]; rfl)
    unfold groupRules
    simp only [hnot1, ↓reduceIte, List.mem_append]
    left; right
    exact List.mem_map.mpr ⟨qSub, Finset.mem_toList.mpr (Finset.mem_attach _ qSub), rfl⟩
