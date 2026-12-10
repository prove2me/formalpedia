-- Prove2me | solution 1 for TuranMatching.ColorCritical.small_X_bound
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:05:49.220981+00:00
-- url     : https://prove2.me/submissions/5d2ef472-4b33-4b16-b9c8-88d471190e97

import Mathlib
import Definitions.hex_4a.hex_65.Def_TuranMatching_ColorCritical_Setting
import Theorems.hex_56.hex_50.Thm_TuranMatching_ColorCritical_vizing_step

open Finset SimpleGraph

namespace TuranMatchingPortSmallX

open TuranMatching.ColorCritical

private lemma degree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (u : (S : Set V)) :
    (G.induce (S : Set V)).degree u ≤ G.degree u.1 := by
  classical
  let F := G.induce (S : Set V)
  rw [← F.card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree u.1]
  have hsub : (F.neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      G.neighborFinset u.1 := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
    exact (G.mem_neighborFinset u.1 w.1).mpr ((F.mem_neighborFinset u w).mp hw)
  simpa using Finset.card_le_card hsub

private lemma matchingNumber_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) :
    TuranMatching.Clique.matchingNumber (G.induce (S : Set V)) ≤
      TuranMatching.Clique.matchingNumber G := by
  classical
  let F := G.induce (S : Set V)
  unfold TuranMatching.Clique.matchingNumber
  have hne : {m | ∃ M : F.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m}.Nonempty := by
    refine ⟨0, ⊥, ?_, by simp⟩
    intro v hv; simp at hv
  have hbdd : BddAbove {m | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m} := by
    refine ⟨#G.edgeFinset, ?_⟩
    rintro m ⟨M, _, rfl⟩
    have hsub : M.edgeSet ⊆ (G.edgeFinset : Set (Sym2 V)) := by
      intro e he; rw [Finset.mem_coe, G.mem_edgeFinset]; exact M.edgeSet_subset he
    have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet G.edgeFinset)
    rwa [Set.ncard_coe_finset] at hle
  refine csSup_le hne ?_
  rintro m ⟨M, hM, rfl⟩
  let M' : G.Subgraph :=
    { verts := Subtype.val '' M.verts
      Adj := fun u v => ∃ (hu : u ∈ (S : Set V)) (hv : v ∈ (S : Set V)), M.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := fun ⟨hu, hv, hadj⟩ => M.adj_sub hadj
      edge_vert := fun ⟨hu, hv, hadj⟩ => ⟨⟨_, hu⟩, M.edge_vert hadj, rfl⟩
      symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ => ⟨hv, hu, M.adj_symm hadj⟩⟩ }
  have hM' : M'.IsMatching := by
    intro v hv
    rcases hv with ⟨⟨v, hvS⟩, hvM, rfl⟩
    obtain ⟨⟨w, hwS⟩, hwAdj, hwUniq⟩ := hM hvM
    refine ⟨w, ⟨hvS, hwS, hwAdj⟩, ?_⟩
    rintro w' ⟨_, hw'S, hw'Adj⟩
    exact congrArg Subtype.val (hwUniq ⟨w', hw'S⟩ hw'Adj)
  have hcard : M'.edgeSet.ncard = M.edgeSet.ncard := by
    have himg : M'.edgeSet = (Sym2.map Subtype.val) '' M.edgeSet := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [Subgraph.mem_edgeSet, Set.mem_image]
      constructor
      · rintro ⟨hu, hv, hadj⟩
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with | _ a b =>
        simp only [Sym2.map_mk] at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a.2, b.2, he'⟩
        · exact ⟨b.2, a.2, M.adj_symm he'⟩
    rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  exact le_csSup hbdd ⟨M', hM', hcard⟩

private lemma card_edgeFinset_le_induce_sdiff_add_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    #G.edgeFinset ≤
      #(G.induce ((Finset.univ \ X : Finset V) : Set V)).edgeFinset + #X * Fintype.card V := by
  let Y : Finset V := Finset.univ \ X
  let emb : Sym2 (Y : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hcov : G.edgeFinset ⊆
      (G.induce (Y : Set V)).edgeFinset.map emb ∪ X.biUnion (fun x => G.incidenceFinset x) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    by_cases huX : u ∈ X
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨u, huX, (G.mem_incidenceFinset u _).mpr ⟨huv, Sym2.mem_mk_left u v⟩⟩)
    · by_cases hvX : v ∈ X
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v, hvX,
            (G.mem_incidenceFinset v _).mpr ⟨huv, Sym2.mem_mk_right u v⟩⟩)
      · have huY : u ∈ (Y : Set V) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huX⟩
        have hvY : v ∈ (Y : Set V) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩
        refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨s(⟨u, huY⟩, ⟨v, hvY⟩), ?_, rfl⟩)
        exact (G.induce (Y : Set V)).mem_edgeFinset.mpr huv
  have hinc : #(X.biUnion fun x => G.incidenceFinset x) ≤ #X * Fintype.card V := by
    calc #(X.biUnion fun x => G.incidenceFinset x)
        ≤ ∑ x ∈ X, #(G.incidenceFinset x) := Finset.card_biUnion_le
      _ = ∑ x ∈ X, G.degree x :=
          Finset.sum_congr rfl fun x _ => G.card_incidenceFinset_eq_degree x
      _ ≤ ∑ _x ∈ X, Fintype.card V :=
          Finset.sum_le_sum fun x _ => by
            rw [← G.card_neighborFinset_eq_degree x]; exact Finset.card_le_univ _
      _ = #X * Fintype.card V := by simp
  calc #G.edgeFinset
      ≤ #((G.induce (Y : Set V)).edgeFinset.map emb ∪ X.biUnion fun x => G.incidenceFinset x) :=
        Finset.card_le_card hcov
    _ ≤ #((G.induce (Y : Set V)).edgeFinset.map emb) + #(X.biUnion fun x => G.incidenceFinset x) :=
        Finset.card_union_le _ _
    _ = #(G.induce (Y : Set V)).edgeFinset + #(X.biUnion fun x => G.incidenceFinset x) := by
        rw [Finset.card_map]
    _ ≤ #(G.induce (Y : Set V)).edgeFinset + #X * Fintype.card V := Nat.add_le_add_left hinc _

end TuranMatchingPortSmallX

open TuranMatching.ColorCritical

theorem solution {n : ℕ} (s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hs : 1 ≤ s) (hG : TuranMatching.Clique.matchingNumber G ≤ s) (hX : #(highDeg G s) < s) :
    #G.edgeFinset < (s - 1) * n + 2 * (s + 1) * s := by
  let X : Finset (Fin n) := highDeg G s
  let Y : Finset (Fin n) := Finset.univ \ X
  have hdegY : ∀ u : (Y : Set (Fin n)), (G.induce (Y : Set (Fin n))).degree u ≤ 2 * s := fun u => by
    have hu_notX : u.1 ∉ X := (Finset.mem_sdiff.mp u.2).2
    have hdeg_u : G.degree u.1 ≤ 2 * s := by
      have : ¬ (2 * s < G.degree u.1) := by simpa [X, highDeg] using hu_notX
      omega
    exact (TuranMatchingPortSmallX.degree_induce_le G Y u).trans hdeg_u
  have hmatchY : TuranMatching.Clique.matchingNumber (G.induce (Y : Set (Fin n))) ≤ s :=
    (TuranMatchingPortSmallX.matchingNumber_induce_le G Y).trans hG
  have hY_edges : #(G.induce (Y : Set (Fin n))).edgeFinset ≤ (2 * s + 1) * s :=
    vizing_step (G.induce (Y : Set (Fin n))) s hdegY hmatchY
  have hsplit := TuranMatchingPortSmallX.card_edgeFinset_le_induce_sdiff_add_mul G X
  rw [Fintype.card_fin] at hsplit
  have hX_mul : #X * n ≤ (s - 1) * n := Nat.mul_le_mul_right n (by dsimp [X]; omega)
  have hlt_s : (2 * s + 1) * s < 2 * (s + 1) * s := by nlinarith
  dsimp only [Y] at hY_edges
  omega
