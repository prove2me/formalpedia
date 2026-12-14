-- Prove2me | solution 1 for ErdosGyarfas617.nine_colours_of_terminal_branches
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T20:46:44.452801+00:00
-- url     : https://prove2.me/submissions/26994565-8075-49b1-96af-44cd5616cb71

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

-- ===== Brooks.lean =====
/-
Brooks's theorem, vendored from google-deepmind/formal-papers
(https://github.com/google-deepmind/formal-papers, files
PaperLib/Combinatorics/SimpleGraph/Degeneracy.lean and PaperLib/Combinatorics/SimpleGraph/Brooks.lean),
licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).

Only the parts needed for Brooks's theorem and the independent-set corollary are kept; the module
system markers were removed and the code was adapted to this project's Mathlib version.
-/

open scoped Finset

namespace SimpleGraph

/-- Added for this project's Mathlib version. -/
theorem ncard_neighborSet {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

section EarlierNeighbors

variable {V W : Type*}

/-- The finset of indices `j < i` whose vertex `ord j` is adjacent in `G` to `ord i`. -/
def earlierNeighborFinset {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)

/-- Definitional expansion of `SimpleGraph.earlierNeighborFinset`. -/
theorem earlierNeighborFinset_def {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    G.earlierNeighborFinset ord i =
      Finset.univ.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i) := rfl

/-- Membership characterization of `SimpleGraph.earlierNeighborFinset`. -/
@[simp, grind =]
theorem mem_earlierNeighborFinset {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Fin n ≃ V} {i j : Fin n} :
    j ∈ G.earlierNeighborFinset ord i ↔ j < i ∧ G.Adj (ord j) (ord i) := by
  simp [earlierNeighborFinset]

/-- Coercion of `SimpleGraph.earlierNeighborFinset` to a subset of `Fin n`. -/
theorem coe_earlierNeighborFinset {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    (G.earlierNeighborFinset ord i : Set (Fin n)) =
      {j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} := by ext j; simp

/-- The cardinality of `G.earlierNeighborFinset ord i` equals the `Set.ncard` of the
corresponding set of earlier adjacent indices. -/
theorem card_earlierNeighborFinset_eq_ncard {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    #(G.earlierNeighborFinset ord i) =
      ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard := by
  rw [← coe_earlierNeighborFinset, Set.ncard_coe_finset]

/-- Every index `i : Fin n` has at most `i.val` earlier neighbors in any ordering `ord`. -/
theorem card_earlierNeighborFinset_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : #(G.earlierNeighborFinset ord i) ≤ i.val := by
  simpa using Finset.card_le_card_of_injOn Fin.val
    (fun _ hj ↦ Finset.mem_range.mpr (mem_earlierNeighborFinset.mp hj).1)
    (fun _ _ _ _ h ↦ Fin.ext h)

/-- Every edge of `G` has a unique larger endpoint under any vertex ordering `ord : Fin n ≃ V`,
so `#G.edgeFinset` equals the sum of the earlier-neighbor counts over all `i : Fin n`. -/
theorem card_edgeFinset_eq_sum_card_earlierNeighborFinset {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] (ord : Fin n ≃ V) :
    #G.edgeFinset = ∑ i : Fin n, #(G.earlierNeighborFinset ord i) := by
  rw [← Finset.card_sigma]; symm
  refine Finset.card_bij (fun p _ ↦ s(ord p.2, ord p.1))
    (fun p hp ↦ mem_edgeFinset.mpr (mem_earlierNeighborFinset.mp (Finset.mem_sigma.mp hp).2).2)
    ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have hlt₁ : p₁.2 < p₁.1 := (mem_earlierNeighborFinset.mp (Finset.mem_sigma.mp hp₁).2).1
    have hlt₂ : p₂.2 < p₂.1 := (mem_earlierNeighborFinset.mp (Finset.mem_sigma.mp hp₂).2).1
    rcases Sym2.eq_iff.mp heq with ⟨h2, h1⟩ | ⟨h21, h12⟩
    · exact Sigma.ext (ord.injective h1) (heq_of_eq (ord.injective h2))
    · exact (lt_asymm (ord.injective h21 ▸ hlt₁) (ord.injective h12 ▸ hlt₂)).elim
  · intro e he
    rw [mem_edgeFinset] at he
    induction e with
    | h u v =>
      rw [mem_edgeSet] at he
      set a : Fin n := ord.symm u; set b : Fin n := ord.symm v
      rcases lt_or_gt_of_ne (fun h ↦ he.ne (ord.symm.injective h)) with hlt | hlt
      · exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ b,
          mem_earlierNeighborFinset.mpr ⟨hlt, by simpa [a, b] using he⟩⟩, by simp [a, b]⟩
      · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
          mem_earlierNeighborFinset.mpr ⟨hlt, by simpa [a, b] using he.symm⟩⟩,
          by simp [a, b, Sym2.eq_swap]⟩

/-- A vertex ordering `ord : Fin n ≃ V` is a *`d`-degeneracy ordering* of `G` if every vertex
`ord i` has at most `d` neighbors `ord j` with `j < i`. -/
def IsDegeneracyOrdering (G : SimpleGraph V) (d : ℕ) {n : ℕ} (ord : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard ≤ d

/-- Definitional expansion of `SimpleGraph.IsDegeneracyOrdering`. -/
theorem isDegeneracyOrdering_def (G : SimpleGraph V) (d : ℕ) {n : ℕ} (ord : Fin n ≃ V) :
    G.IsDegeneracyOrdering d ord =
      ∀ i : Fin n, ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard ≤ d := rfl

/-- Logical characterization of `SimpleGraph.IsDegeneracyOrdering`. -/
@[simp, grind =]
theorem isDegeneracyOrdering_iff {G : SimpleGraph V} {d n : ℕ} {ord : Fin n ≃ V} :
    G.IsDegeneracyOrdering d ord ↔
      ∀ i : Fin n, ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard ≤ d :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsDegeneracyOrdering` via `earlierNeighborFinset`. -/
theorem isDegeneracyOrdering_iff_card_earlierNeighborFinset_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {d n : ℕ} {ord : Fin n ≃ V} :
    G.IsDegeneracyOrdering d ord ↔ ∀ i : Fin n, #(G.earlierNeighborFinset ord i) ≤ d := by
  simp only [isDegeneracyOrdering_iff, card_earlierNeighborFinset_eq_ncard]

/-- Degeneracy orderings are monotone in the degeneracy bound `d`. -/
theorem IsDegeneracyOrdering.mono {G : SimpleGraph V} {d₁ d₂ n : ℕ} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d₁ ord) (hle : d₁ ≤ d₂) : G.IsDegeneracyOrdering d₂ ord :=
  fun i ↦ (h i).trans hle

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsDegeneracyOrdering`. -/
theorem IsDegeneracyOrdering.mono_graph {G H : SimpleGraph V} {d n : ℕ} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d ord) (hHG : H ≤ G) : H.IsDegeneracyOrdering d ord := by
  intro i
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (h i)
  exact fun _ hj ↦ ⟨hj.1, hHG hj.2⟩

/-- Graph isomorphisms transport degeneracy orderings. -/
theorem Iso.isDegeneracyOrdering_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {d n : ℕ} {ord : Fin n ≃ V} :
    H.IsDegeneracyOrdering d (ord.trans e.toEquiv) ↔ G.IsDegeneracyOrdering d ord := by
  simp only [SimpleGraph.isDegeneracyOrdering_iff, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
    e.map_adj_iff]

/-- Every vertex ordering of the edgeless graph `⊥` is a `d`-degeneracy ordering. -/
theorem isDegeneracyOrdering_bot {n : ℕ} (d : ℕ) (ord : Fin n ≃ V) :
    (⊥ : SimpleGraph V).IsDegeneracyOrdering d ord := fun _ ↦ by simp

/-- Every vertex ordering on a subsingleton vertex type is a `d`-degeneracy ordering. -/
theorem IsDegeneracyOrdering.of_subsingleton [Subsingleton V] {G : SimpleGraph V} {n : ℕ}
    (d : ℕ) (ord : Fin n ≃ V) : G.IsDegeneracyOrdering d ord := by
  intro i
  have hempty : ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)) = ∅ := by
    ext j; simp [Subsingleton.elim (ord j) (ord i)]
  simp [hempty]

/-- Edge bound from a `d`-degeneracy ordering: `#G.edgeFinset ≤ d * (Fintype.card V - 1)`. -/
theorem IsDegeneracyOrdering.card_edgeFinset_le_mul_sub_one [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d n : ℕ} {ord : Fin n ≃ V} (h : G.IsDegeneracyOrdering d ord) :
    #G.edgeFinset ≤ d * (Fintype.card V - 1) := by
  classical
  have hcard : n = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr ord
  rw [G.card_edgeFinset_eq_sum_card_earlierNeighborFinset ord]
  have hord := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp h
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ, Nat.eq_zero_of_le_zero (G.card_earlierNeighborFinset_le ord 0), zero_add]
    calc ∑ i : Fin m, #(G.earlierNeighborFinset ord i.succ)
        ≤ ∑ _ : Fin m, d := Finset.sum_le_sum fun i _ ↦ hord i.succ
      _ = d * m := by simp [mul_comm]
      _ = d * (Fintype.card V - 1) := by rw [← hcard, Nat.add_sub_cancel]

/-- Edge bound from a `d`-degeneracy ordering: `#G.edgeFinset ≤ d * Fintype.card V`. -/
theorem IsDegeneracyOrdering.card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d n : ℕ} {ord : Fin n ≃ V} (h : G.IsDegeneracyOrdering d ord) :
    #G.edgeFinset ≤ d * Fintype.card V :=
  h.card_edgeFinset_le_mul_sub_one.trans (Nat.mul_le_mul_left d (Nat.sub_le _ _))

/-- A simple graph `G` is *`d`-degenerate* if there exists a `d`-degeneracy ordering
`ord : Fin (Nat.card V) ≃ V` of its vertices. -/
def IsDegenerate (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ ord : Fin (Nat.card V) ≃ V, G.IsDegeneracyOrdering d ord

/-- Definitional expansion of `SimpleGraph.IsDegenerate`. -/
theorem isDegenerate_def (G : SimpleGraph V) (d : ℕ) :
    G.IsDegenerate d = ∃ ord : Fin (Nat.card V) ≃ V, G.IsDegeneracyOrdering d ord := rfl

/-- Logical characterization of `SimpleGraph.IsDegenerate`. -/
theorem isDegenerate_iff {G : SimpleGraph V} {d : ℕ} :
    G.IsDegenerate d ↔ ∃ ord : Fin (Nat.card V) ≃ V, G.IsDegeneracyOrdering d ord := Iff.rfl

/-- `G.IsDegenerate d` holds if and only if there exist `n : ℕ` and a `d`-degeneracy ordering
`ord : Fin n ≃ V`. -/
theorem isDegenerate_iff_exists_equiv_fin {G : SimpleGraph V} {d : ℕ} :
    G.IsDegenerate d ↔ ∃ (n : ℕ) (ord : Fin n ≃ V), G.IsDegeneracyOrdering d ord := by
  refine ⟨fun ⟨ord, hord⟩ ↦ ⟨Nat.card V, ord, hord⟩, fun ⟨n, ord, hord⟩ ↦ ?_⟩
  have hcard : Nat.card V = n := by simpa [Nat.card_fin] using (Nat.card_congr ord).symm
  let e : Fin (Nat.card V) ≃ V := (Fin.castOrderIso hcard).toEquiv.trans ord
  refine ⟨e, fun i ↦ ?_⟩
  have heq : ({j : Fin (Nat.card V) | j < i ∧ G.Adj (e j) (e i)} : Set (Fin (Nat.card V))) =
      (Fin.castOrderIso hcard).symm '' ({j : Fin n | j < Fin.castOrderIso hcard i ∧
        G.Adj (ord j) (ord (Fin.castOrderIso hcard i))} : Set (Fin n)) := by
    ext j
    refine ⟨fun hj ↦ ⟨Fin.castOrderIso hcard j,
      ⟨(Fin.castOrderIso hcard).lt_iff_lt.mpr hj.1, hj.2⟩, by simp⟩, ?_⟩
    rintro ⟨k, ⟨hklt, hkadj⟩, rfl⟩
    exact ⟨(Fin.castOrderIso hcard).lt_iff_lt.mp (by simpa using hklt), by simpa [e] using hkadj⟩
  rw [heq, Set.ncard_image_of_injective _ (Fin.castOrderIso hcard).symm.injective]
  exact hord (Fin.castOrderIso hcard i)

/-- `SimpleGraph.IsDegenerate` is monotone in the degeneracy bound `d`. -/
theorem IsDegenerate.mono {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : G.IsDegenerate d₁) (hle : d₁ ≤ d₂) : G.IsDegenerate d₂ :=
  let ⟨ord, hord⟩ := h; ⟨ord, hord.mono hle⟩

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsDegenerate`. -/
theorem IsDegenerate.mono_graph {G H : SimpleGraph V} {d : ℕ}
    (h : G.IsDegenerate d) (hHG : H ≤ G) : H.IsDegenerate d :=
  let ⟨ord, hord⟩ := h; ⟨ord, hord.mono_graph hHG⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsDegenerate`. -/
theorem Iso.isDegenerate_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} :
    G.IsDegenerate d ↔ H.IsDegenerate d := by
  rw [isDegenerate_iff_exists_equiv_fin, isDegenerate_iff_exists_equiv_fin]
  exact ⟨fun ⟨n, ord, hord⟩ ↦ ⟨n, ord.trans e.toEquiv, e.isDegeneracyOrdering_iff.mpr hord⟩,
    fun ⟨n, ord, hord⟩ ↦ ⟨n, ord.trans e.symm.toEquiv, e.symm.isDegeneracyOrdering_iff.mpr hord⟩⟩

/-- Every finite edgeless graph `⊥` is `d`-degenerate for every `d : ℕ`. -/
theorem isDegenerate_bot [Finite V] (d : ℕ) : (⊥ : SimpleGraph V).IsDegenerate d :=
  ⟨(Finite.equivFin V).symm, isDegeneracyOrdering_bot d _⟩

/-- Every graph on a subsingleton vertex type is `d`-degenerate for every `d : ℕ`. -/
theorem IsDegenerate.of_subsingleton [Subsingleton V] {G : SimpleGraph V} (d : ℕ) :
    G.IsDegenerate d :=
  ⟨(Finite.equivFin V).symm, IsDegeneracyOrdering.of_subsingleton d _⟩

/-- Edge bound for `d`-degenerate graphs: `#G.edgeFinset ≤ d * (Fintype.card V - 1)`. -/
theorem IsDegenerate.card_edgeFinset_le_mul_sub_one [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (h : G.IsDegenerate d) :
    #G.edgeFinset ≤ d * (Fintype.card V - 1) :=
  let ⟨_, hord⟩ := h; hord.card_edgeFinset_le_mul_sub_one

/-- Edge bound for `d`-degenerate graphs: `#G.edgeFinset ≤ d * Fintype.card V`. -/
theorem IsDegenerate.card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (h : G.IsDegenerate d) :
    #G.edgeFinset ≤ d * Fintype.card V :=
  let ⟨_, hord⟩ := h; hord.card_edgeFinset_le

end EarlierNeighbors

/-! ### Subgraph Degeneracy and Equivalence on Finite Graphs -/

section SubgraphDegeneracy

variable {V W : Type*}

/-- A simple graph `G` on an arbitrary vertex type `V` is *`d`-subgraph-degenerate* if every
nonempty finite subset `S ⊆ V` contains a vertex with at most `d` neighbors in `S`. -/
def IsSubgraphDegenerate (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ S : Set V, S.Finite → S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d

/-- Definitional expansion of `SimpleGraph.IsSubgraphDegenerate`. -/
theorem isSubgraphDegenerate_def (G : SimpleGraph V) (d : ℕ) :
    G.IsSubgraphDegenerate d =
      ∀ S : Set V, S.Finite → S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d := rfl

/-- Logical characterization of `SimpleGraph.IsSubgraphDegenerate`. -/
@[simp, grind =]
theorem isSubgraphDegenerate_iff {G : SimpleGraph V} {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ∀ S : Set V, S.Finite → S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d := Iff.rfl

private lemma ncard_induce_neighborSet_eq (G : SimpleGraph V) (S : Set V) (v : S) :
    ((G.induce S).neighborSet v).ncard = {w ∈ S | G.Adj v.1 w}.ncard := by
  have himg : Subtype.val '' (G.induce S).neighborSet v = {w ∈ S | G.Adj v.1 w} := by
    ext w
    exact ⟨fun ⟨⟨_, hu⟩, hadj, rfl⟩ ↦ ⟨hu, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Characterization of `SimpleGraph.IsSubgraphDegenerate` via degrees in induced subgraphs on
nonempty `Finset V`s. -/
theorem isSubgraphDegenerate_iff_forall_induce {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ∀ S : Finset V, S.Nonempty → ∃ v : (S : Set V), (G.induce (S : Set V)).degree v ≤ d := by
  constructor
  · intro h S hS
    obtain ⟨v, hv, hcard⟩ := h (S : Set V) S.finite_toSet hS
    exact ⟨⟨v, hv⟩, by rwa [← ncard_neighborSet, ncard_induce_neighborSet_eq]⟩
  · intro h S hSfin hSne
    classical
    obtain ⟨v, hv⟩ := h hSfin.toFinset (by simpa using hSne)
    rw [← ncard_neighborSet, ncard_induce_neighborSet_eq] at hv
    exact ⟨v.1, by simpa using v.2, by simpa using hv⟩

/-- Characterization of `SimpleGraph.IsSubgraphDegenerate` via `SimpleGraph.minDegree` of induced
subgraphs on nonempty `Finset V`s. -/
theorem isSubgraphDegenerate_iff_forall_induce_minDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ∀ S : Finset V, S.Nonempty → (G.induce (S : Set V)).minDegree ≤ d := by
  rw [isSubgraphDegenerate_iff_forall_induce]
  refine forall₂_congr fun S hS ↦ ?_
  have : Nonempty (S : Set V) := hS.coe_sort
  refine ⟨fun ⟨v, hv⟩ ↦ ((G.induce (S : Set V)).minDegree_le_degree v).trans hv, fun hmin ↦ ?_⟩
  obtain ⟨v, hv⟩ := (G.induce (S : Set V)).exists_minimal_degree_vertex
  exact ⟨v, hv ▸ hmin⟩

/-- `SimpleGraph.IsSubgraphDegenerate` is monotone in the degeneracy bound `d`. -/
theorem IsSubgraphDegenerate.mono {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : G.IsSubgraphDegenerate d₁) (hle : d₁ ≤ d₂) : G.IsSubgraphDegenerate d₂ := fun S hf hn ↦
  let ⟨v, hv, hc⟩ := h S hf hn; ⟨v, hv, hc.trans hle⟩

/-- Pulling back along any injective graph homomorphism preserves
`SimpleGraph.IsSubgraphDegenerate`. -/
theorem IsSubgraphDegenerate.of_hom_injective {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (f : H →g G) (hf : Function.Injective f) :
    H.IsSubgraphDegenerate d := by
  intro S hSfin hSne
  obtain ⟨_, ⟨v, hvS, rfl⟩, hcard⟩ := h (f '' S) (hSfin.image f) (hSne.image f)
  have hsub : f '' {w ∈ S | H.Adj v w} ⊆ {w ∈ f '' S | G.Adj (f v) w} := by
    rintro _ ⟨w, ⟨hwS, hadj⟩, rfl⟩
    exact ⟨⟨w, hwS, rfl⟩, f.map_adj hadj⟩
  refine ⟨v, hvS, ?_⟩
  calc {w ∈ S | H.Adj v w}.ncard
      = (f '' {w ∈ S | H.Adj v w}).ncard := (Set.ncard_image_of_injective _ hf).symm
    _ ≤ {w ∈ f '' S | G.Adj (f v) w}.ncard :=
        Set.ncard_le_ncard hsub ((hSfin.image f).subset fun _ hw ↦ hw.1)
    _ ≤ d := hcard

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsSubgraphDegenerate`. -/
theorem IsSubgraphDegenerate.mono_graph {G H : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (hHG : H ≤ G) : H.IsSubgraphDegenerate d :=
  h.of_hom_injective (Hom.ofLE hHG) Function.injective_id

/-- Induced embeddings preserve `SimpleGraph.IsSubgraphDegenerate` contravariantly. -/
theorem IsSubgraphDegenerate.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (f : H ↪g G) : H.IsSubgraphDegenerate d :=
  h.of_hom_injective f.toHom f.injective

/-- Every induced subgraph of a `d`-subgraph-degenerate graph is `d`-subgraph-degenerate. -/
theorem IsSubgraphDegenerate.induce {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (T : Set V) : (G.induce T).IsSubgraphDegenerate d :=
  h.of_embedding (Embedding.induce T)

/-- Graph isomorphisms preserve `SimpleGraph.IsSubgraphDegenerate`. -/
theorem Iso.isSubgraphDegenerate_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} :
    G.IsSubgraphDegenerate d ↔ H.IsSubgraphDegenerate d :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- The edgeless graph `⊥` is `d`-subgraph-degenerate for every `d : ℕ`. -/
theorem isSubgraphDegenerate_bot (d : ℕ) : (⊥ : SimpleGraph V).IsSubgraphDegenerate d :=
  fun _ _ ⟨v, hv⟩ ↦ ⟨v, hv, by simp⟩

/-- Every graph on a subsingleton vertex type is `d`-subgraph-degenerate for every `d : ℕ`. -/
theorem IsSubgraphDegenerate.of_subsingleton [Subsingleton V] {G : SimpleGraph V} (d : ℕ) :
    G.IsSubgraphDegenerate d := by
  intro S _ ⟨v, hv⟩
  have hempty : {w ∈ S | G.Adj v w} = ∅ := by ext w; simp [Subsingleton.elim v w]
  exact ⟨v, hv, by simp [hempty]⟩

/-- Every finite graph is `G.maxDegree`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsSubgraphDegenerate G.maxDegree := by
  intro S _ ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  calc {w ∈ S | G.Adj v w}.ncard
      ≤ (G.neighborSet v).ncard := Set.ncard_le_ncard (fun _ hw ↦ hw.2) (Set.toFinite _)
    _ = G.degree v := ncard_neighborSet G v
    _ ≤ G.maxDegree := G.degree_le_maxDegree v

/-- Any graph admitting a `d`-degeneracy ordering is `d`-subgraph-degenerate. -/
theorem IsDegeneracyOrdering.isSubgraphDegenerate {G : SimpleGraph V} {d n : ℕ}
    {ord : Fin n ≃ V} (h : G.IsDegeneracyOrdering d ord) : G.IsSubgraphDegenerate d := by
  intro S hSfin hSne
  classical
  let T : Finset (Fin n) := hSfin.toFinset.image ord.symm
  have hTne : T.Nonempty := (by simpa using hSne : hSfin.toFinset.Nonempty).image ord.symm
  let imax : Fin n := T.max' hTne
  obtain ⟨v, hvS', hv_eq⟩ := Finset.mem_image.mp (Finset.max'_mem T hTne)
  have hord_imax : ord imax = v := by
    have : ord (ord.symm v) = v := ord.apply_symm_apply v
    rwa [hv_eq] at this
  refine ⟨v, hSfin.mem_toFinset.mp hvS', ?_⟩
  have hsub : ord.symm '' {w ∈ S | G.Adj v w} ⊆
      {j : Fin n | j < imax ∧ G.Adj (ord j) (ord imax)} := by
    rintro _ ⟨w, ⟨hwS, hadj⟩, rfl⟩
    have hle : ord.symm w ≤ imax :=
      Finset.le_max' T _ (Finset.mem_image_of_mem ord.symm (hSfin.mem_toFinset.mpr hwS))
    have hne : ord.symm w ≠ imax := fun heq ↦ hadj.ne' (by simpa [hord_imax] using congrArg ord heq)
    exact ⟨lt_of_le_of_ne hle hne, by simpa [hord_imax] using hadj.symm⟩
  calc {w ∈ S | G.Adj v w}.ncard
      = (ord.symm '' {w ∈ S | G.Adj v w}).ncard :=
        (Set.ncard_image_of_injective _ ord.symm.injective).symm
    _ ≤ ({j : Fin n | j < imax ∧ G.Adj (ord j) (ord imax)} : Set (Fin n)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ d := h imax

/-- Every `d`-degenerate graph is `d`-subgraph-degenerate. -/
theorem IsDegenerate.isSubgraphDegenerate {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDegenerate d) : G.IsSubgraphDegenerate d :=
  let ⟨_, hord⟩ := h; hord.isSubgraphDegenerate

private lemma exists_isDegeneracyOrdering_induce_finset {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ ord : Fin n ≃ (S : Set V), (G.induce (S : Set V)).IsDegeneracyOrdering d ord := by
  intro n
  induction n with
  | zero =>
    intro S hS
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
    have : IsEmpty ((∅ : Finset V) : Set V) := by rw [Finset.coe_empty]; infer_instance
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) _, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro S hS
    classical
    obtain ⟨v, hvS, hdeg⟩ := h (S : Set V) S.finite_toSet (Finset.card_pos.mp (by omega))
    have hvFin : v ∈ S := hvS
    let S' : Finset V := S.erase v
    obtain ⟨ord', hord'⟩ := ih S' (by rw [Finset.card_erase_of_mem hvFin, hS]; omega)
    let f : Fin (m + 1) → (S : Set V) :=
      Fin.lastCases ⟨v, hvFin⟩ fun k ↦ ⟨(ord' k).1, Finset.mem_of_mem_erase (ord' k).2⟩
    have hf_last : f (Fin.last m) = ⟨v, hvFin⟩ := Fin.lastCases_last
    have hf_cast : ∀ k : Fin m, (f k.castSucc).1 = (ord' k).1 := fun k ↦ by simp [f]
    have hf_inj : Function.Injective f := by
      refine Fin.lastCases ?_ (fun k₁ ↦ ?_)
      · refine Fin.lastCases (fun _ ↦ rfl) fun k₂ heq ↦ ?_
        exact ((Finset.mem_erase.mp (ord' k₂).2).1
          (by simpa [hf_last, hf_cast] using congrArg Subtype.val heq.symm)).elim
      · refine Fin.lastCases (fun heq ↦ ?_) fun k₂ heq ↦ ?_
        · exact ((Finset.mem_erase.mp (ord' k₁).2).1
            (by simpa [hf_last, hf_cast] using congrArg Subtype.val heq)).elim
        · exact congrArg Fin.castSucc <| ord'.injective <|
            Subtype.ext (by simpa [hf_cast] using congrArg Subtype.val heq)
    have hf_surj : Function.Surjective f := by
      rintro ⟨w, hwS⟩
      by_cases hwv : w = v
      · exact ⟨Fin.last m, by rw [hf_last]; exact Subtype.ext hwv.symm⟩
      · have hwS' : w ∈ S' := Finset.mem_erase.mpr ⟨hwv, hwS⟩
        refine ⟨Fin.castSucc (ord'.symm ⟨w, hwS'⟩), Subtype.ext ?_⟩
        rw [hf_cast]
        exact congrArg Subtype.val (ord'.apply_symm_apply ⟨w, hwS'⟩)
    let ord : Fin (m + 1) ≃ (S : Set V) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hord_last : (ord (Fin.last m)).1 = v := by change (f (Fin.last m)).1 = v; rw [hf_last]
    have hord_cast : ∀ k : Fin m, (ord k.castSucc).1 = (ord' k).1 := hf_cast
    refine ⟨ord, Fin.lastCases ?_ (fun k ↦ ?_)⟩
    · have hsub :
          (fun j : Fin (m + 1) ↦ (ord j).1) ''
            ({j : Fin (m + 1) | j < Fin.last m ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1))) ⊆
          {w ∈ (S : Set V) | G.Adj v w} := by
        rintro _ ⟨j, ⟨_, hadj⟩, rfl⟩
        exact ⟨(ord j).2, (hord_last ▸ hadj : G.Adj (ord j).1 v).symm⟩
      calc ({j : Fin (m + 1) | j < Fin.last m ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1))).ncard
          = ((fun j : Fin (m + 1) ↦ (ord j).1) ''
              ({j : Fin (m + 1) | j < Fin.last m ∧
                (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1)))).ncard
            := (Set.ncard_image_of_injective _ (Subtype.val_injective.comp ord.injective)).symm
        _ ≤ {w ∈ (S : Set V) | G.Adj v w}.ncard :=
            Set.ncard_le_ncard hsub (S.finite_toSet.subset fun _ hw ↦ hw.1)
        _ ≤ d := hdeg
    · have heq :
          ({j : Fin (m + 1) | j < Fin.castSucc k ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.castSucc k))} : Set (Fin (m + 1))) =
            Fin.castSucc ''
              ({j : Fin m | j < k ∧
                (G.induce (S' : Set V)).Adj (ord' j) (ord' k)} : Set (Fin m)) := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Set.mem_ofPred_eq, Set.mem_image, Fin.castSucc_ne_last, and_false,
            exists_false, iff_false, not_and]
          exact fun hlt _ ↦ (not_lt_of_ge (Fin.le_last k.castSucc)) hlt
        · refine ⟨fun ⟨hjlt, hadj⟩ ↦ ⟨j', ⟨Fin.castSucc_lt_castSucc_iff.mp hjlt, ?_⟩, rfl⟩, ?_⟩
          · change G.Adj (ord' j').1 (ord' k).1
            rw [← hord_cast j', ← hord_cast k]; exact hadj
          · rintro ⟨j'', ⟨hjlt, hadj⟩, heq'⟩
            obtain rfl : j'' = j' := Fin.castSucc_injective m heq'
            refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hjlt, ?_⟩
            change G.Adj (ord j''.castSucc).1 (ord k.castSucc).1
            rw [hord_cast j'', hord_cast k]; exact hadj
      rw [heq, Set.ncard_image_of_injective _ (Fin.castSucc_injective m)]
      exact hord' k

/-- On a finite vertex type, every `d`-subgraph-degenerate graph admits a `d`-degeneracy
ordering. -/
theorem IsSubgraphDegenerate.isDegenerate [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.IsDegenerate d := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨ord, hord⟩ :=
    exists_isDegeneracyOrdering_induce_finset h (Fintype.card V) Finset.univ Finset.card_univ
  rw [isDegenerate_iff_exists_equiv_fin]
  have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G := by
    rw [Finset.coe_univ]; exact G.induceUnivIso
  exact ⟨Fintype.card V, ord.trans hiso.toEquiv, hiso.isDegeneracyOrdering_iff.mpr hord⟩

/-- On a finite vertex type, `d`-subgraph-degeneracy is equivalent to `d`-degeneracy. -/
theorem isSubgraphDegenerate_iff_isDegenerate [Finite V] {G : SimpleGraph V} {d : ℕ} :
    G.IsSubgraphDegenerate d ↔ G.IsDegenerate d :=
  ⟨IsSubgraphDegenerate.isDegenerate, IsDegenerate.isSubgraphDegenerate⟩

/-- Induced-subgraph edge bound for `d`-subgraph-degenerate graphs: every finite induced subgraph
on `S : Finset V` has at most `d * (S.card - 1)` edges. -/
theorem IsSubgraphDegenerate.card_edgeFinset_induce_le_mul_sub_one {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (S : Finset V) [Fintype (G.induce (S : Set V)).edgeSet] :
    #(G.induce (S : Set V)).edgeFinset ≤ d * (S.card - 1) := by
  simpa [Fintype.card_coe] using (h.induce (S : Set V)).isDegenerate.card_edgeFinset_le_mul_sub_one

/-- Induced-subgraph edge bound for `d`-subgraph-degenerate graphs: every finite induced subgraph
on `S : Finset V` has at most `d * S.card` edges. -/
theorem IsSubgraphDegenerate.card_edgeFinset_induce_le {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (S : Finset V) [Fintype (G.induce (S : Set V)).edgeSet] :
    #(G.induce (S : Set V)).edgeFinset ≤ d * S.card :=
  (h.card_edgeFinset_induce_le_mul_sub_one S).trans (Nat.mul_le_mul_left d (Nat.sub_le _ _))

end SubgraphDegeneracy

section Greedy

variable {V : Type*}


/-- Greedy coloring along a `d`-degeneracy ordering: any graph admitting a `d`-degeneracy ordering
is `(d + 1)`-colorable. -/
theorem IsDegeneracyOrdering.colorable {d n : ℕ} {G : SimpleGraph V} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d ord) : G.Colorable (d + 1) := by
  induction n generalizing V with
  | zero =>
    have : IsEmpty V := ord.symm.isEmpty
    exact Colorable.of_isEmpty (d + 1)
  | succ m ih =>
    classical
    let v_last : V := ord (Fin.last m)
    let S : Set V := {w : V | w ≠ v_last}
    let f : Fin m → S := fun k ↦
      ⟨ord k.castSucc, fun heq ↦ Fin.castSucc_ne_last k (ord.injective heq)⟩
    have hf_inj : Function.Injective f := fun _ _ heq ↦
      Fin.castSucc_injective m (ord.injective (congrArg Subtype.val heq))
    have hf_surj : Function.Surjective f := by
      rintro ⟨w, hw⟩
      have hne : ord.symm w ≠ Fin.last m := fun heq ↦ hw (by simp [v_last, ← heq])
      exact ⟨(ord.symm w).castPred hne, Subtype.ext (by simp [f])⟩
    let ord' : Fin m ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hord'_val : ∀ k : Fin m, (ord' k).1 = ord k.castSucc := fun _ ↦ rfl
    have hord' : (G.induce S).IsDegeneracyOrdering d ord' := by
      intro k
      have hsub :
          Fin.castSucc '' ({j : Fin m | j < k ∧
            (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m)) ⊆
          {j : Fin (m + 1) | j < k.castSucc ∧ G.Adj (ord j) (ord k.castSucc)} := by
        rintro _ ⟨_, ⟨hjlt, hadj⟩, rfl⟩
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hjlt, hadj⟩
      calc ({j : Fin m | j < k ∧ (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m)).ncard
          = (Fin.castSucc '' ({j : Fin m | j < k ∧
              (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m))).ncard :=
            (Set.ncard_image_of_injective _ (Fin.castSucc_injective m)).symm
        _ ≤ ({j : Fin (m + 1) | j < k.castSucc ∧
              G.Adj (ord j) (ord k.castSucc)} : Set (Fin (m + 1))).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ d := h k.castSucc
    obtain ⟨C'⟩ := ih hord'
    let nbrs : Finset (Fin m) := Finset.univ.filter fun k ↦ G.Adj (ord k.castSucc) v_last
    have hnbrs_le : #nbrs ≤ d := by
      have hsub : nbrs.image Fin.castSucc ⊆ G.earlierNeighborFinset ord (Fin.last m) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact mem_earlierNeighborFinset.mpr ⟨Fin.castSucc_lt_last k, (Finset.mem_filter.mp hk).2⟩
      calc #nbrs = #(nbrs.image Fin.castSucc) :=
            (Finset.card_image_of_injective _ (Fin.castSucc_injective m)).symm
        _ ≤ #(G.earlierNeighborFinset ord (Fin.last m)) := Finset.card_le_card hsub
        _ ≤ d := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp h (Fin.last m)
    let used : Finset (Fin (d + 1)) := nbrs.image fun k ↦ C' (ord' k)
    have hlt : #used < #(Finset.univ : Finset (Fin (d + 1))) := by
      calc #used ≤ #nbrs := Finset.card_image_le
        _ ≤ d := hnbrs_le
        _ < d + 1 := Nat.lt_succ_self d
        _ = #(Finset.univ : Finset (Fin (d + 1))) := by simp
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have havoid : ∀ {x : V} (hx : x ≠ v_last), G.Adj x v_last → C' ⟨x, hx⟩ ≠ c₀ := by
      intro x hx hadj hcol
      let k : Fin m := ord'.symm ⟨x, hx⟩
      have hxk : ord k.castSucc = x := by
        rw [← hord'_val k]; exact congrArg Subtype.val (ord'.apply_symm_apply ⟨x, hx⟩)
      have hk_mem : k ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk.symm ▸ hadj⟩
      exact hc₀ (Finset.mem_image.mpr ⟨k, hk_mem, by simpa [k] using hcol⟩)
    refine ⟨Coloring.mk (fun v ↦ if hv : v = v_last then c₀ else C' ⟨v, hv⟩) ?_⟩
    intro u w hadj
    by_cases hu : u = v_last <;> by_cases hw : w = v_last
    · subst hu; subst hw; exact (G.loopless.irrefl _ hadj).elim
    · simp only [hu, hw, ↓reduceDIte]; exact (havoid hw (hu ▸ hadj).symm).symm
    · simp only [hu, hw, ↓reduceDIte]; exact havoid hu (hw ▸ hadj)
    · simp only [hu, hw, ↓reduceDIte]; exact C'.valid hadj

/-- Every `d`-degenerate graph is `(d + 1)`-colorable. -/
theorem IsDegenerate.colorable_of_finite {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDegenerate d) : G.Colorable (d + 1) :=
  let ⟨_, hord⟩ := h; hord.colorable

/-- Every finite `d`-subgraph-degenerate graph is `(d + 1)`-colorable. -/
theorem IsSubgraphDegenerate.colorable_of_finite [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.Colorable (d + 1) :=
  h.isDegenerate.colorable_of_finite


end Greedy

section Helpers

variable {V : Type*}

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma degree_induce_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype S] (v : S) :
    (G.induce S).degree v ≤ G.degree v.1 := by
  classical
  refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ Finset.mem_coe.mpr
    ((mem_neighborFinset G v.1 w.1).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma degree_induce_eq_of_neighbors_mem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] (v : S) (h : ∀ w, G.Adj v.1 w → w ∈ S) :
    (G.induce S).degree v = G.degree v.1 := by
  classical
  refine le_antisymm (degree_induce_le v)
    (Finset.card_le_card_of_injOn (fun w ↦ if hw : w ∈ S then ⟨w, hw⟩ else v) ?_ ?_)
  · intro w hw
    have hadj : G.Adj v.1 w := (mem_neighborFinset G v.1 w).mp hw
    have hwS : w ∈ S := h w hadj
    simp only [hwS, ↓reduceDIte]
    exact Finset.mem_coe.mpr ((mem_neighborFinset (G.induce S) v ⟨w, hwS⟩).mpr hadj)
  · intro w₁ hw₁ w₂ hw₂ heq
    have hw₁S : w₁ ∈ S := h w₁ ((mem_neighborFinset G v.1 w₁).mp hw₁)
    have hw₂S : w₂ ∈ S := h w₂ ((mem_neighborFinset G v.1 w₂).mp hw₂)
    simp only [hw₁S, hw₂S, ↓reduceDIte] at heq
    exact congrArg Subtype.val heq

private lemma cliqueFree_induce {G : SimpleGraph V} {m : ℕ} (h : G.CliqueFree m) (S : Set V) :
    (G.induce S).CliqueFree m := by
  intro s hs
  refine h (s.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨?_, by simpa using hs.2⟩
  rintro _ ha _ hb hab
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
  exact hs.1 ha' hb' (fun hEq ↦ hab (congrArg Subtype.val hEq))

private lemma card_subtype_lt_of_notMem [Fintype V] {S : Set V} [Fintype S] {w : V} (hw : w ∉ S) :
    Fintype.card S < Fintype.card V := by
  classical
  rw [← Set.toFinset_card, ← Finset.card_univ]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun h ↦ hw (Set.mem_toFinset.mp (h ▸ Finset.mem_univ w))⟩)

end Helpers

/-! ### Connected Non-Regular Degeneracy Coloring -/

section NonRegular

variable {V : Type*}

/-- Every finite connected graph with maximum degree at most `k` and at least one vertex of degree
strictly less than `k` is `(k - 1)`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_connected_of_exists_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ k)
    (hlt : ∃ v, G.degree v < k) : G.IsSubgraphDegenerate (k - 1) := by
  obtain ⟨v₀, hv₀⟩ := hlt
  intro S _ hSne
  by_cases hv₀S : v₀ ∈ S
  · refine ⟨v₀, hv₀S, ?_⟩
    calc {w ∈ S | G.Adj v₀ w}.ncard
        ≤ (G.neighborSet v₀).ncard := Set.ncard_le_ncard (fun _ hw ↦ hw.2) (Set.toFinite _)
      _ = G.degree v₀ := ncard_neighborSet G v₀
      _ ≤ k - 1 := Nat.le_sub_one_of_lt hv₀
  · obtain ⟨u, huS⟩ := hSne
    obtain ⟨p⟩ := hconn u v₀
    obtain ⟨x, hxS, y, hyS, hxy⟩ := exists_adj_mem_notMem_of_walk p huS hv₀S
    refine ⟨x, hxS, ?_⟩
    have hlt' : {w ∈ S | G.Adj x w}.ncard < (G.neighborSet x).ncard :=
      Set.ncard_lt_ncard ⟨fun _ hw ↦ hw.2, fun hsub ↦ hyS (hsub hxy).1⟩ (Set.toFinite _)
    rw [ncard_neighborSet G x] at hlt'
    exact Nat.le_sub_one_of_lt (lt_of_lt_of_le hlt' (hdeg x))

/-- Every finite connected graph with maximum degree at most `k` and at least one vertex of degree
strictly less than `k` is `k`-colorable. -/
theorem colorable_of_connected_of_exists_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ k)
    (hlt : ∃ v, G.degree v < k) : G.Colorable k := by
  have ⟨_, hv₀⟩ := hlt
  have hk : k - 1 + 1 = k := by omega
  rw [← hk]
  exact (isSubgraphDegenerate_of_connected_of_exists_degree_lt hconn hdeg hlt).colorable_of_finite

end NonRegular

section Brooks

variable {V : Type*}

/-- Predicate on a vertex list `L` asserting that every entry `v ≠ r` has a neighbor appearing
strictly later in `L`. -/
private def HasLaterNeighbor (G : SimpleGraph V) (r : V) : List V → Prop
  | [] => True
  | v :: tail => (v = r ∨ ∃ w ∈ tail, G.Adj v w) ∧ HasLaterNeighbor G r tail

private lemma exists_hasLaterNeighbor_list [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (r : V) :
    ∃ L : List V, L.Nodup ∧ (∀ v : V, v ∈ L) ∧ HasLaterNeighbor G r L := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hgrow : ∀ (n : ℕ) (L : List V), Fintype.card V - L.length = n →
      L.Nodup → r ∈ L → HasLaterNeighbor G r L →
      ∃ L' : List V, L'.Nodup ∧ (∀ v : V, v ∈ L') ∧ HasLaterNeighbor G r L' := by
    intro n
    induction n with
    | zero =>
      intro L hlen hnd _ hhl
      refine ⟨L, hnd, fun v ↦ ?_, hhl⟩
      have hcard : L.toFinset.card = Fintype.card V := by
        rw [List.toFinset_card_of_nodup hnd]
        have hle : L.length ≤ Fintype.card V := by
          simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ L.toFinset
        omega
      exact List.mem_toFinset.mp ((Finset.eq_univ_of_card _ hcard) ▸ Finset.mem_univ v)
    | succ m ih =>
      intro L hlen hnd hrL hhl
      have hlt : L.toFinset.card < Fintype.card V := by
        rw [List.toFinset_card_of_nodup hnd]; omega
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ L := by
        by_contra hall; push Not at hall
        have huniv : L.toFinset = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun v ↦ List.mem_toFinset.mpr (hall v)
        rw [huniv, Finset.card_univ] at hlt; omega
      obtain ⟨p⟩ := hconn r w
      obtain ⟨a, haL, b, hbL, hab⟩ := exists_adj_mem_notMem_of_walk (S := {u | u ∈ L}) p hrL hw
      exact ih (b :: L) (by simp only [List.length_cons]; omega)
        (List.nodup_cons.mpr ⟨hbL, hnd⟩) (List.mem_cons_of_mem b hrL)
        ⟨Or.inr ⟨a, haL, hab.symm⟩, hhl⟩
  exact hgrow (Fintype.card V - 1) [r] rfl (List.nodup_singleton r) (List.mem_singleton_self r)
    ⟨Or.inl rfl, trivial⟩

private lemma extend_cherry_coloring [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ k) {r x y : V} (hrx : G.Adj r x) (hry : G.Adj r y) (hxy_ne : x ≠ y) :
    ∀ (M : List V) (S : Finset V), M.Nodup → HasLaterNeighbor G r M →
      (∀ v : V, v ∈ M ↔ v ∉ S) → ∀ (hxS : x ∈ S) (hyS : y ∈ S),
      (∃ C : (G.induce (S : Set V)).Coloring (Fin k), C ⟨x, hxS⟩ = C ⟨y, hyS⟩) →
      G.Colorable k := by
  classical
  intro M
  induction M with
  | nil =>
    intro S _ _ hpart _ _ ⟨C, _⟩
    have hS : ∀ v : V, v ∈ S := fun v ↦ by simpa using (hpart v).not_left
    exact ⟨Coloring.mk (fun v ↦ C ⟨v, hS v⟩) fun h ↦ C.valid h⟩
  | cons v tail ih =>
    intro S hnd hhl hpart hxS hyS ⟨C, hCxy⟩
    have hv_notS : v ∉ S := (hpart v).mp List.mem_cons_self
    let nbrS : Finset V := (G.neighborFinset v).filter (· ∈ S)
    let used : Finset (Fin k) := nbrS.attach.image fun u ↦ C ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
    have hused_lt : #used < k := by
      rcases hhl.1 with hvr | ⟨w, hw_tail, hvw⟩
      · have hx_nbr : x ∈ nbrS :=
          Finset.mem_filter.mpr ⟨(mem_neighborFinset G v x).mpr (hvr ▸ hrx), hxS⟩
        have hy_nbr : y ∈ nbrS :=
          Finset.mem_filter.mpr ⟨(mem_neighborFinset G v y).mpr (hvr ▸ hry), hyS⟩
        have hsub : used ⊆ (nbrS.erase y).attach.image fun u ↦
            C ⟨u.1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase u.2)).2⟩ := by
          intro c hc
          obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hc
          by_cases huy : u = y
          · subst huy
            exact Finset.mem_image.mpr ⟨⟨x, Finset.mem_erase.mpr ⟨hxy_ne, hx_nbr⟩⟩,
              Finset.mem_attach _ _, hCxy⟩
          · exact Finset.mem_image.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨huy, hu⟩⟩,
              Finset.mem_attach _ _, rfl⟩
        calc #used ≤ #((nbrS.erase y).attach.image fun u ↦
                C ⟨u.1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase u.2)).2⟩) :=
              Finset.card_le_card hsub
          _ ≤ #(nbrS.erase y).attach := Finset.card_image_le
          _ = #(nbrS.erase y) := Finset.card_attach
          _ = #nbrS - 1 := Finset.card_erase_of_mem hy_nbr
          _ ≤ G.degree v - 1 := Nat.sub_le_sub_right
              (by rw [← card_neighborFinset_eq_degree]
                  exact Finset.card_le_card (Finset.filter_subset _ _)) 1
          _ < k := by have := hdeg v; omega
      · have hw_notS : w ∉ S := (hpart w).mp (List.mem_cons_of_mem v hw_tail)
        have hss : nbrS ⊂ G.neighborFinset v := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq ↦
            hw_notS (Finset.mem_filter.mp (heq.symm ▸ (mem_neighborFinset G v w).mpr hvw)).2⟩
        calc #used ≤ #nbrS.attach := Finset.card_image_le
          _ = #nbrS := Finset.card_attach
          _ < #(G.neighborFinset v) := Finset.card_lt_card hss
          _ = G.degree v := card_neighborFinset_eq_degree G v
          _ ≤ k := hdeg v
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card (by simpa using hused_lt :
      #used < #(Finset.univ : Finset (Fin k)))
    have havoid : ∀ u (huS : u ∈ S), G.Adj v u → C ⟨u, huS⟩ ≠ c₀ := fun u huS hvu hEq ↦
      hc₀ (Finset.mem_image.mpr ⟨⟨u, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G v u).mpr hvu, huS⟩⟩, Finset.mem_attach _ _, hEq⟩)
    let S' : Finset V := insert v S
    let C' : (G.induce (S' : Set V)).Coloring (Fin k) :=
      Coloring.mk (fun u ↦ if h : u.1 = v then c₀ else
        C ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩) <| by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have hab' : G.Adj a b := hab
        by_cases hav : a = v <;> by_cases hbv : b = v
        · exact (hab'.ne (hav.trans hbv.symm)).elim
        · simp only [hav, hbv, ↓reduceDIte]
          exact (havoid b ((Finset.mem_insert.mp hb).resolve_left hbv) (hav ▸ hab')).symm
        · simp only [hav, hbv, ↓reduceDIte]
          exact havoid a ((Finset.mem_insert.mp ha).resolve_left hav) (hbv ▸ hab'.symm)
        · simp only [hav, hbv, ↓reduceDIte]; exact C.valid hab'
    have hC'xy : C' ⟨x, Finset.mem_insert_of_mem hxS⟩ = C' ⟨y, Finset.mem_insert_of_mem hyS⟩ := by
      have hxv : x ≠ v := fun h ↦ hv_notS (h ▸ hxS)
      have hyv : y ≠ v := fun h ↦ hv_notS (h ▸ hyS)
      change (if h : x = v then c₀ else C ⟨x, _⟩) = (if h : y = v then c₀ else C ⟨y, _⟩)
      simp only [hxv, hyv, ↓reduceDIte]; exact hCxy
    refine ih S' (List.nodup_cons.mp hnd).2 hhl.2 (fun u ↦ ?_)
      (Finset.mem_insert_of_mem hxS) (Finset.mem_insert_of_mem hyS) ⟨C', hC'xy⟩
    have := hpart u
    have hv_nt : v ∉ tail := (List.nodup_cons.mp hnd).1
    simp only [S', Finset.mem_insert, List.mem_cons, not_or] at this ⊢
    exact ⟨fun hu ↦ ⟨fun h ↦ hv_nt (h ▸ hu), this.mp (Or.inr hu)⟩,
      fun ⟨hne, huS⟩ ↦ (this.mpr huS).resolve_left hne⟩

private lemma colorable_of_cherry [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ k) {r x y : V}
    (hrx : G.Adj r x) (hry : G.Adj r y) (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hconn : (G.induce ({x, y}ᶜ : Set V)).Connected) : G.Colorable k := by
  classical
  have hr_mem : r ∈ ({x, y}ᶜ : Set V) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hrx.ne, hry.ne⟩
  obtain ⟨Lsub, hLsub_nd, hLsub_all, hLsub_hl⟩ := exists_hasLaterNeighbor_list hconn ⟨r, hr_mem⟩
  let L : List V := Lsub.map Subtype.val
  have hL_hl : HasLaterNeighbor G r L := by
    clear hLsub_all
    induction Lsub with
    | nil => trivial
    | cons a tail ih =>
      rcases hLsub_hl with ⟨ha, htail⟩
      refine ⟨?_, ih (List.nodup_cons.mp hLsub_nd).2 htail⟩
      rcases ha with rfl | ⟨w, hw, hadj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w.1, List.mem_map_of_mem hw, hadj⟩
  let S₀ : Finset V := {x, y}
  let C₀ : (G.induce (S₀ : Set V)).Coloring (Fin k) :=
    Coloring.mk (fun _ ↦ ⟨0, hk⟩) <| by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : G.Adj a b := hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab'.ne rfl).elim
      · rw [Finset.mem_singleton.mp hb'] at hab'; exact (hxy_nadj hab').elim
      · rw [Finset.mem_singleton.mp ha'] at hab'; exact (hxy_nadj hab'.symm).elim
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab'
        exact (hab'.ne rfl).elim
  refine extend_cherry_coloring hdeg hrx hry hxy_ne L S₀
    (hLsub_nd.map Subtype.val_injective) hL_hl (fun v ↦ ?_)
    (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    ⟨C₀, rfl⟩
  simp only [L, S₀, List.mem_map, Subtype.exists, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun ⟨w, hw, _, hEq⟩ ↦ hEq ▸ hw, fun hv ↦ ⟨v, hv, hLsub_all ⟨v, by simpa using hv⟩, rfl⟩⟩

private lemma colorable_glue_at_vertex {G : SimpleGraph V} {k : ℕ} {v : V} {S₁ S₂ : Set V}
    (hv₁ : v ∈ S₁) (hv₂ : v ∈ S₂) (hcov : ∀ w, w ∈ S₁ ∨ w ∈ S₂)
    (hsep : ∀ a ∈ S₁, ∀ b ∈ S₂, G.Adj a b → a = v ∨ b = v)
    (hcol₁ : (G.induce S₁).Colorable k) (hcol₂ : (G.induce S₂).Colorable k) :
    G.Colorable k := by
  classical
  obtain ⟨C₁⟩ := hcol₁; obtain ⟨C₂⟩ := hcol₂
  let σ : Fin k ≃ Fin k := Equiv.swap (C₂ ⟨v, hv₂⟩) (C₁ ⟨v, hv₁⟩)
  let C₂' : (G.induce S₂).Coloring (Fin k) :=
    Coloring.mk (fun w ↦ σ (C₂ w)) fun h ↦ σ.injective.ne (C₂.valid h)
  have hagree : C₂' ⟨v, hv₂⟩ = C₁ ⟨v, hv₁⟩ := Equiv.swap_apply_left _ _
  refine ⟨Coloring.mk (fun w ↦ if hw : w ∈ S₁ then C₁ ⟨w, hw⟩ else
    C₂' ⟨w, (hcov w).resolve_left hw⟩) ?_⟩
  intro a b hab
  by_cases ha : a ∈ S₁ <;> by_cases hb : b ∈ S₁
  · simp only [ha, hb, ↓reduceDIte]; exact C₁.valid hab
  · simp only [ha, hb, ↓reduceDIte]
    rcases hsep a ha b ((hcov b).resolve_left hb) hab with rfl | rfl
    · rw [← hagree]; exact C₂'.valid hab
    · exact (hb hv₁).elim
  · simp only [ha, hb, ↓reduceDIte]
    rcases hsep b hb a ((hcov a).resolve_left ha) hab.symm with rfl | rfl
    · rw [← hagree]; exact C₂'.valid hab
    · exact (ha hv₁).elim
  · simp only [ha, hb, ↓reduceDIte]; exact C₂'.valid hab

/-- A proper connected component `S` of `H \ {c}` separated from the rest of `H` by the cut-vertex
`c`. -/
private structure IsCutComp {W : Type*} (H : SimpleGraph W) (c : W) (S : Finset W) : Prop where
  nonempty : S.Nonempty
  notMem : c ∉ S
  exists_outside : ∃ w : W, w ≠ c ∧ w ∉ S
  connected : (H.induce (S : Set W)).Connected
  boundary : ∀ a ∈ S, ∀ b : W, H.Adj a b → b = c ∨ b ∈ S

private lemma exists_isCutComp_of_not_connected [Finite V] {H : SimpleGraph V}
    {c w : V} (hwc : w ≠ c) (hnc : ¬ (H.induce ({c}ᶜ : Set V)).Connected) :
    ∃ S : Finset V, w ∈ S ∧ IsCutComp H c S := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let Hc := H.induce ({c}ᶜ : Set V)
  let comp : Hc.ConnectedComponent := Hc.connectedComponentMk ⟨w, hwc⟩
  let S : Finset V := Finset.univ.filter fun u ↦ ∃ hu : u ≠ c, (⟨u, hu⟩ : ({c}ᶜ : Set V)) ∈ comp
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwc, rfl⟩
  have hcS : c ∉ S := fun h ↦ let ⟨hc, _⟩ := (Finset.mem_filter.mp h).2; hc rfl
  have hex_out : ∃ z : V, z ≠ c ∧ z ∉ S := by
    by_contra hall; push Not at hall
    apply hnc
    have : Nonempty ({c}ᶜ : Set V) := ⟨⟨w, hwc⟩⟩
    exact Connected.mk fun a b ↦ ConnectedComponent.eq.mp
      ((Finset.mem_filter.mp (hall a.1 a.2)).2.2.trans
        (Finset.mem_filter.mp (hall b.1 b.2)).2.2.symm)
  have hS_conn : (H.induce (S : Set V)).Connected := by
    have : Nonempty (S : Set V) := ⟨⟨w, hwS⟩⟩
    refine Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
    obtain ⟨ha_ne, ha_c⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb_ne, hb_c⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨p⟩ : Hc.Reachable ⟨a, ha_ne⟩ ⟨b, hb_ne⟩ :=
      ConnectedComponent.eq.mp (ha_c.trans hb_c.symm)
    have hwalk : ∀ {x y : ({c}ᶜ : Set V)} (q : Hc.Walk x y) (hx : x ∈ comp),
        (H.induce (S : Set V)).Reachable
          ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2, hx⟩⟩
          ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2,
            (ConnectedComponent.eq.mpr ⟨q⟩).symm.trans hx⟩⟩ := by
      intro x y q
      induction q with
      | nil => intro _; exact Reachable.refl _
      | @cons u v z huv r ih =>
        intro hu
        have hv : v ∈ comp := (comp.mem_supp_congr_adj huv).mp hu
        have hadjS : (H.induce (S : Set V)).Adj
            ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, u.2, hu⟩⟩
            ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2, hv⟩⟩ := huv
        exact Reachable.trans (Adj.reachable hadjS) (ih hv)
    exact hwalk p ha_c
  refine ⟨S, hwS, ⟨⟨w, hwS⟩, hcS, hex_out, hS_conn, fun a ha b hab ↦ ?_⟩⟩
  by_cases hbc : b = c
  · exact Or.inl hbc
  · obtain ⟨ha_ne, ha_c⟩ := (Finset.mem_filter.mp ha).2
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbc,
      (comp.mem_supp_congr_adj (show Hc.Adj ⟨a, ha_ne⟩ ⟨b, hbc⟩ from hab)).mp ha_c⟩)

private lemma not_cut_of_minimal_isCutComp [Finite V] {H : SimpleGraph V}
    (hHconn : H.Connected) {R : Finset V} {c : V} {S : Finset V}
    (hS : IsCutComp H c S) (hSR : S ⊆ R)
    (hmin : ∀ c' S', IsCutComp H c' S' → S' ⊆ R → #S ≤ #S')
    {x : V} (hxS : x ∈ S) : (H.induce ({x}ᶜ : Set V)).Connected := by
  have : Fintype V := Fintype.ofFinite V
  classical
  by_contra hnc
  have hcx : c ≠ x := fun h ↦ hS.notMem (h ▸ hxS)
  have hcompl_reach : ∀ (z : V) (hzS : z ∉ S),
      (H.induce ({x}ᶜ : Set V)).Reachable ⟨z, fun h ↦ hzS (h ▸ hxS)⟩ ⟨c, hcx⟩ := by
    intro z hzS
    obtain ⟨p⟩ := hHconn z c
    have haux : ∀ {a b : V}, H.Walk a b → ∀ (haS : a ∉ S), b = c →
        (H.induce ({x}ᶜ : Set V)).Reachable ⟨a, fun h ↦ haS (h ▸ hxS)⟩ ⟨c, hcx⟩ := by
      intro a b q
      induction q with
      | nil => intro _ rfl; exact Reachable.refl _
      | @cons u v w huv r ih =>
        intro huS hw
        by_cases hvS : v ∈ S
        · rcases hS.boundary v hvS u huv.symm with rfl | hu'
          · exact Reachable.refl _
          · exact (huS hu').elim
        · have hadjx : (H.induce ({x}ᶜ : Set V)).Adj
              ⟨u, fun h ↦ huS (h ▸ hxS)⟩ ⟨v, fun h ↦ hvS (h ▸ hxS)⟩ := huv
          exact Reachable.trans (Adj.reachable hadjx) (ih hvS hw)
    exact haux p hzS rfl
  obtain ⟨y, hyx, hy_not_reach⟩ : ∃ y : V, ∃ hyx : y ≠ x,
      ¬ (H.induce ({x}ᶜ : Set V)).Reachable ⟨y, hyx⟩ ⟨c, hcx⟩ := by
    by_contra hall; push Not at hall
    have : Nonempty ({x}ᶜ : Set V) := ⟨⟨c, hcx⟩⟩
    exact hnc (Connected.mk fun a b ↦ (hall a.1 a.2).trans (hall b.1 b.2).symm)
  obtain ⟨S', hyS', hS'⟩ := exists_isCutComp_of_not_connected hyx hnc
  have hS'_sub : S' ⊆ S.erase x := by
    intro u huS'
    have hux : u ≠ x := fun h ↦ hS'.notMem (h ▸ huS')
    refine Finset.mem_erase.mpr ⟨hux, ?_⟩
    by_contra huS
    obtain ⟨p⟩ := hS'.connected ⟨y, hyS'⟩ ⟨u, huS'⟩
    let hmap : H.induce (S' : Set V) →g H.induce ({x}ᶜ : Set V) :=
      { toFun := fun a ↦ ⟨a.1, fun h ↦ hS'.notMem (h ▸ a.2)⟩, map_rel' := id }
    have hyu : (H.induce ({x}ᶜ : Set V)).Reachable ⟨y, hyx⟩ ⟨u, hux⟩ :=
      ⟨(p.map hmap).copy rfl rfl⟩
    exact hy_not_reach (hyu.trans (hcompl_reach u huS))
  have hlt : #S' < #S := (Finset.card_le_card hS'_sub).trans_lt (Finset.card_erase_lt_of_mem hxS)
  have hge := hmin x S' hS' (hS'_sub.trans ((Finset.erase_subset x S).trans hSR))
  omega

private lemma exists_cherry_caseA [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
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

private lemma exists_two_disjoint_minimal_cutComps [Fintype V] {H : SimpleGraph V}
    (hHconn : H.Connected) (hcard : 3 ≤ Fintype.card V)
    {c₀ : V} (hc₀ : ¬ (H.induce ({c₀}ᶜ : Set V)).Connected) :
    ∃ (c₁ c₂ : V) (S₁ S₂ : Finset V), IsCutComp H c₁ S₁ ∧ IsCutComp H c₂ S₂ ∧
      (∀ y ∈ S₂, y ≠ c₁ ∧ y ∉ S₁) ∧
      (∀ x ∈ S₁, (H.induce ({x}ᶜ : Set V)).Connected) ∧
      (∀ y ∈ S₂, (H.induce ({y}ᶜ : Set V)).Connected) := by
  classical
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ≠ c₀ := by
    by_contra hall; push Not at hall
    have := Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm; omega
  obtain ⟨S₀, _, hS₀⟩ := exists_isCutComp_of_not_connected hw₀ hc₀
  have hex₁ : ∃ n, ∃ c S, IsCutComp H c S ∧ #S = n := ⟨#S₀, c₀, S₀, hS₀, rfl⟩
  obtain ⟨c₁, S₁, hS₁, hcard₁⟩ := Nat.find_spec hex₁
  have hmin₁ : ∀ c' S', IsCutComp H c' S' → S' ⊆ Finset.univ → #S₁ ≤ #S' := fun c' S' hS' _ ↦
    hcard₁ ▸ Nat.find_min' hex₁ ⟨c', S', hS', rfl⟩
  let R : Finset V := (insert c₁ S₁)ᶜ
  obtain ⟨w₁, hw₁_ne, hw₁_notS₁⟩ := hS₁.exists_outside
  have hnc₁ : ¬ (H.induce ({c₁}ᶜ : Set V)).Connected := by
    intro hc
    obtain ⟨a, haS₁⟩ := hS₁.nonempty
    obtain ⟨p⟩ := hc ⟨a, fun h ↦ hS₁.notMem (h ▸ haS₁)⟩ ⟨w₁, hw₁_ne⟩
    obtain ⟨x, hxS₁, y, hyS₁, hxy⟩ :=
      exists_adj_mem_notMem_of_walk (S := {z : ({c₁}ᶜ : Set V) | z.1 ∈ S₁}) p haS₁ hw₁_notS₁
    exact (hS₁.boundary x.1 hxS₁ y.1 hxy).elim y.2 hyS₁
  obtain ⟨S_out, hw₁_out, hS_out⟩ := exists_isCutComp_of_not_connected hw₁_ne hnc₁
  have hS_out_sub : S_out ⊆ R := by
    intro z hz
    rw [Finset.mem_compl, Finset.mem_insert, not_or]
    refine ⟨fun h ↦ hS_out.notMem (h ▸ hz), fun hzS₁ ↦ ?_⟩
    obtain ⟨p⟩ := hS_out.connected ⟨z, hz⟩ ⟨w₁, hw₁_out⟩
    obtain ⟨a, haS₁, b, hbS₁, hab⟩ :=
      exists_adj_mem_notMem_of_walk (S := {q : (S_out : Set V) | q.1 ∈ S₁}) p hzS₁ hw₁_notS₁
    exact (hS₁.boundary a.1 haS₁ b.1 hab).elim (fun h ↦ hS_out.notMem (h ▸ b.2)) hbS₁
  have hex₂ : ∃ n, ∃ c S, IsCutComp H c S ∧ S ⊆ R ∧ #S = n :=
    ⟨#S_out, c₁, S_out, hS_out, hS_out_sub, rfl⟩
  obtain ⟨c₂, S₂, hS₂, hS₂_sub, hcard₂⟩ := Nat.find_spec hex₂
  have hmin₂ : ∀ c' S', IsCutComp H c' S' → S' ⊆ R → #S₂ ≤ #S' := fun c' S' hS' hsub' ↦
    hcard₂ ▸ Nat.find_min' hex₂ ⟨c', S', hS', hsub', rfl⟩
  exact ⟨c₁, c₂, S₁, S₂, hS₁, hS₂,
    fun y hy ↦ by simpa only [Finset.mem_insert, not_or] using Finset.mem_compl.mp (hS₂_sub hy),
    fun x hx ↦ not_cut_of_minimal_isCutComp hHconn hS₁ (Finset.subset_univ S₁) hmin₁ hx,
    fun y hy ↦ not_cut_of_minimal_isCutComp hHconn hS₂ hS₂_sub hmin₂ hy⟩

private lemma connected_compl_pair_of_cutComp [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) {u : V} (hdeg_u : G.degree u = k)
    {c₁ x y : ({u}ᶜ : Set V)} {S₁ : Finset ({u}ᶜ : Set V)}
    (hS₁ : IsCutComp (G.induce ({u}ᶜ : Set V)) c₁ S₁)
    (hxS₁ : x ∈ S₁) (hyc₁ : y ≠ c₁) (hyS₁ : y ∉ S₁)
    (hHx : ((G.induce ({u}ᶜ : Set V)).induce ({x}ᶜ)).Connected)
    (hHy : ((G.induce ({u}ᶜ : Set V)).induce ({y}ᶜ)).Connected) :
    (G.induce ({x.1, y.1}ᶜ : Set V)).Connected := by
  classical
  have hmem_xy : ∀ {z : ({u}ᶜ : Set V)}, z ≠ x → z ≠ y → z.1 ∈ ({x.1, y.1}ᶜ : Set V) :=
    fun hzx hzy h ↦ h.elim (fun heq ↦ hzx (Subtype.ext heq)) (fun heq ↦ hzy (Subtype.ext heq))
  have hc₁_mem : c₁.1 ∈ ({x.1, y.1}ᶜ : Set V) :=
    hmem_xy (fun h ↦ hS₁.notMem (h ▸ hxS₁)) hyc₁.symm
  have hreach_H : ∀ (v : ({u}ᶜ : Set V)) (hv : v.1 ∈ ({x.1, y.1}ᶜ : Set V)),
      (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable ⟨v.1, hv⟩ ⟨c₁.1, hc₁_mem⟩ := by
    intro v hv
    have hvx : v ≠ x := fun h ↦ hv (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))
    have hvy : v ≠ y := fun h ↦ hv (Set.mem_insert_iff.mpr (Or.inr (congrArg Subtype.val h)))
    by_cases hvS₁ : v ∈ S₁
    · obtain ⟨p⟩ := hHx ⟨v, hvx⟩ ⟨c₁, fun h ↦ hS₁.notMem (h ▸ hxS₁)⟩
      have haux : ∀ {a b : ({x}ᶜ : Set ({u}ᶜ : Set V))},
          ((G.induce ({u}ᶜ : Set V)).induce ({x}ᶜ)).Walk a b → ∀ (ha : a.1 ∈ S₁), b.1 ∉ S₁ →
          (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable
            ⟨a.1.1, hmem_xy a.2 (fun h ↦ hyS₁ (h ▸ ha))⟩ ⟨c₁.1, hc₁_mem⟩ := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact (hb ha).elim
        | @cons a₁ a₂ b' ha₁₂ r ih =>
          intro ha₁ hb'
          by_cases ha₂ : a₂.1 ∈ S₁
          · have hadj : (G.induce ({x.1, y.1}ᶜ : Set V)).Adj
                ⟨a₁.1.1, hmem_xy a₁.2 (fun h ↦ hyS₁ (h ▸ ha₁))⟩
                ⟨a₂.1.1, hmem_xy a₂.2 (fun h ↦ hyS₁ (h ▸ ha₂))⟩ := ha₁₂
            exact Reachable.trans (Adj.reachable hadj) (ih ha₂ hb')
          · rcases hS₁.boundary a₁.1 ha₁ a₂.1 ha₁₂ with hc_eq | ha₂'
            · exact Adj.reachable (show G.Adj a₁.1.1 c₁.1 from hc_eq ▸ ha₁₂)
            · exact (ha₂ ha₂').elim
      exact haux p hvS₁ hS₁.notMem
    · obtain ⟨p⟩ := hHy ⟨v, hvy⟩ ⟨c₁, hyc₁.symm⟩
      have haux : ∀ {a b : ({y}ᶜ : Set ({u}ᶜ : Set V))},
          ((G.induce ({u}ᶜ : Set V)).induce ({y}ᶜ)).Walk a b → ∀ (ha : a.1 ∉ S₁), b.1 = c₁ →
          (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable
            ⟨a.1.1, hmem_xy (fun h ↦ ha (h ▸ hxS₁)) a.2⟩ ⟨c₁.1, hc₁_mem⟩ := by
        intro a b q
        induction q with
        | nil => intro _ rfl; exact Reachable.refl _
        | @cons a₁ a₂ b' ha₁₂ r ih =>
          intro ha₁ hb'
          by_cases ha₂ : a₂.1 ∈ S₁
          · rcases hS₁.boundary a₂.1 ha₂ a₁.1 ha₁₂.symm with hc_eq | ha₁'
            · exact (by subst hc_eq; exact Reachable.refl _)
            · exact (ha₁ ha₁').elim
          · have hadj : (G.induce ({x.1, y.1}ᶜ : Set V)).Adj
                ⟨a₁.1.1, hmem_xy (fun h ↦ ha₁ (h ▸ hxS₁)) a₁.2⟩
                ⟨a₂.1.1, hmem_xy (fun h ↦ ha₂ (h ▸ hxS₁)) a₂.2⟩ := ha₁₂
            exact Reachable.trans (Adj.reachable hadj) (ih ha₂ hb')
      exact haux p hvS₁ rfl
  have hreach_all : ∀ z : ({x.1, y.1}ᶜ : Set V),
      (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable z ⟨c₁.1, hc₁_mem⟩ := by
    intro z
    by_cases hzu : z.1 = u
    · have hnot_sub : ¬ G.neighborFinset u ⊆ ({x.1, y.1} : Finset V) := fun hsub ↦ by
        have hc := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree, hdeg_u] at hc
        have : #({x.1, y.1} : Finset V) ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨w, hw_nbr, hw_not⟩ := Finset.not_subset.mp hnot_sub
      have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw_nbr
      have hw_mem : w ∈ ({x.1, y.1}ᶜ : Set V) := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_compl_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff] using hw_not
      exact (Adj.reachable (show (G.induce ({x.1, y.1}ᶜ : Set V)).Adj z ⟨w, hw_mem⟩ from by
        change G.Adj z.1 w; rw [hzu]; exact huw)).trans (hreach_H ⟨w, huw.ne'⟩ hw_mem)
    · exact hreach_H ⟨z.1, hzu⟩ z.2
  have : Nonempty ({x.1, y.1}ᶜ : Set V) := ⟨⟨c₁.1, hc₁_mem⟩⟩
  exact Connected.mk fun a b ↦ (hreach_all a).trans (hreach_all b).symm

private lemma exists_cherry_of_twoConnected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hconn : G.Connected) (hreg : ∀ v, G.degree v = k)
    (hclique : G.CliqueFree (k + 1)) (h2conn : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) :
    ∃ r x y : V, G.Adj r x ∧ G.Adj r y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by
  classical
  obtain ⟨u⟩ := hconn.nonempty
  let H := G.induce ({u}ᶜ : Set V)
  by_cases hH2 : ∀ w : ({u}ᶜ : Set V), (H.induce ({w}ᶜ)).Connected
  · exact exists_cherry_caseA hconn hreg hclique hH2
  · push Not at hH2
    obtain ⟨c₀, hc₀⟩ := hH2
    have hV_ge : 3 ≤ Fintype.card ({u}ᶜ : Set V) := by
      have hc := Finset.card_le_card (show G.neighborFinset u ⊆ Finset.univ.erase u from fun z hz ↦
        Finset.mem_erase.mpr ⟨((mem_neighborFinset G u z).mp hz).ne', Finset.mem_univ z⟩)
      rw [card_neighborFinset_eq_degree, hreg u, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ] at hc
      have hcompl : Fintype.card ({u}ᶜ : Set V) = Fintype.card V - 1 := by
        rw [← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl, Set.toFinset_singleton,
          Finset.card_singleton]
      omega
    obtain ⟨c₁, c₂, S₁, S₂, hS₁, hS₂, hS₂_sub, hHx_all, hHy_all⟩ :=
      exists_two_disjoint_minimal_cutComps (h2conn u) hV_ge hc₀
    have hex_adj_u : ∀ (c : ({u}ᶜ : Set V)) (S : Finset ({u}ᶜ : Set V)),
        IsCutComp H c S → ∃ x ∈ S, G.Adj u x.1 := by
      intro c S hS
      by_contra hnone; push Not at hnone
      obtain ⟨a, haS⟩ := hS.nonempty
      have hac : a.1 ≠ c.1 := fun h ↦ hS.notMem (Subtype.ext h ▸ haS)
      have huc : u ≠ c.1 := fun h ↦ c.2 (h ▸ Set.mem_singleton u)
      obtain ⟨p⟩ := h2conn c.1 ⟨a.1, hac⟩ ⟨u, huc⟩
      let T : Set ({c.1}ᶜ : Set V) := {z | ∃ hz : z.1 ≠ u, (⟨z.1, hz⟩ : ({u}ᶜ : Set V)) ∈ S}
      obtain ⟨p₁, ⟨hp₁u, hp₁S⟩, p₂, hp₂T, hp₁₂⟩ :=
        exists_adj_mem_notMem_of_walk (S := T) p ⟨a.2, haS⟩ (fun ⟨h, _⟩ ↦ h rfl)
      have hp₁₂' : G.Adj p₁.1 p₂.1 := hp₁₂
      by_cases hp₂u : p₂.1 = u
      · rw [hp₂u] at hp₁₂'; exact hnone ⟨p₁.1, hp₁u⟩ hp₁S hp₁₂'.symm
      · rcases hS.boundary ⟨p₁.1, hp₁u⟩ hp₁S ⟨p₂.1, hp₂u⟩ hp₁₂' with heq | hmem
        · exact p₂.2 (congrArg Subtype.val heq)
        · exact hp₂T ⟨hp₂u, hmem⟩
    obtain ⟨x, hxS₁, hux⟩ := hex_adj_u c₁ S₁ hS₁
    obtain ⟨y, hyS₂, huy⟩ := hex_adj_u c₂ S₂ hS₂
    have hyR : y ≠ c₁ ∧ y ∉ S₁ := hS₂_sub y hyS₂
    exact ⟨u, x.1, y.1, hux, huy, fun h ↦ hyR.2 (Subtype.ext h ▸ hxS₁),
      fun h ↦ (hS₁.boundary x hxS₁ y h).elim hyR.1 hyR.2,
      connected_compl_pair_of_cutComp hk (hreg u) hS₁ hxS₁ hyR.1 hyR.2
        (hHx_all x hxS₁) (hHy_all y hyS₂)⟩

private lemma brooks_strong_ind {k : ℕ} (hk : 3 ≤ k) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v, G.degree v ≤ k) → G.CliqueFree (k + 1) → G.Colorable k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ hn hdeg hclique
    classical
    by_cases hconn : G.Connected
    · by_cases hlt : ∃ v, G.degree v < k
      · exact colorable_of_connected_of_exists_degree_lt hconn hdeg hlt
      · push Not at hlt
        have hreg : ∀ v, G.degree v = k := fun v ↦ le_antisymm (hdeg v) (hlt v)
        by_cases h2conn : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected
        · obtain ⟨r, x, y, hrx, hry, hxy_ne, hxy_nadj, hxy_conn⟩ :=
            exists_cherry_of_twoConnected hk hconn hreg hclique h2conn
          exact colorable_of_cherry (by omega) hdeg hrx hry hxy_ne hxy_nadj hxy_conn
        · push Not at h2conn
          obtain ⟨v, hv_nc⟩ := h2conn
          obtain ⟨w, hw_nbr⟩ : (G.neighborFinset v).Nonempty :=
            Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hreg v]; omega)
          obtain ⟨S, hwS, hS⟩ :=
            exists_isCutComp_of_not_connected ((mem_neighborFinset G v w).mp hw_nbr).ne' hv_nc
          let S₁ : Set V := insert v (S : Set V); let S₂ : Set V := (S : Set V)ᶜ
          have hcard₁ : Fintype.card S₁ < n := by
            obtain ⟨z, hzv, hzS⟩ := hS.exists_outside
            exact hn ▸ card_subtype_lt_of_notMem (w := z) (fun hz ↦ hz.elim hzv hzS)
          have hcard₂ : Fintype.card S₂ < n :=
            hn ▸ card_subtype_lt_of_notMem (w := w) (by simp [S₂, hwS])
          refine colorable_glue_at_vertex (Set.mem_insert v _) hS.notMem
            (fun u ↦ by by_cases hu : u ∈ S <;> simp [S₂, hu])
            (fun a ha b hb hab ↦ ha.elim Or.inl fun haS ↦
              (hS.boundary a haS b hab).elim Or.inr fun hbS ↦ (hb hbS).elim)
            (ih _ hcard₁ (G.induce S₁) rfl
              (fun x ↦ (degree_induce_le x).trans (hdeg x.1)) (cliqueFree_induce hclique S₁))
            (ih _ hcard₂ (G.induce S₂) rfl
              (fun x ↦ (degree_induce_le x).trans (hdeg x.1)) (cliqueFree_induce hclique S₂))
    · cases isEmpty_or_nonempty V with
      | inl _ => exact Colorable.of_isEmpty k
      | inr _ =>
        rw [colorable_iff_forall_connectedComponent]
        intro C
        change (G.induce C.supp).Colorable k
        have hlt_card : Fintype.card C.supp < n := by
          obtain ⟨w, hw⟩ : ∃ w : V, w ∉ C.supp := by
            by_contra hall; push Not at hall
            exact hconn (Connected.mk fun a b ↦
              ConnectedComponent.eq.mp ((hall a).trans (hall b).symm))
          exact hn ▸ card_subtype_lt_of_notMem hw
        exact ih _ hlt_card (G.induce C.supp) rfl
          (fun x ↦ (degree_induce_le x).trans (hdeg x.1)) (cliqueFree_induce hclique C.supp)

/-- **Brooks' Theorem**: Every finite simple graph with `∀ v, G.degree v ≤ k` (`3 ≤ k`) that
contains no `(k + 1)`-clique is `k`-colorable. -/
theorem colorable_of_forall_degree_le_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k :=
  brooks_strong_ind hk (Fintype.card V) G rfl hdeg hclique

/-- **Brooks' Theorem** (in terms of `maxDegree`): Every finite simple graph with
`G.maxDegree ≤ k` (`3 ≤ k`) that contains no `(k + 1)`-clique is `k`-colorable. -/
theorem colorable_of_maxDegree_le_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : G.maxDegree ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k :=
  colorable_of_forall_degree_le_of_cliqueFree hk
    (fun v ↦ (G.degree_le_maxDegree v).trans hdeg) hclique

end Brooks

section IndepBound

variable {V : Type*}

/-- Pigeonhole independent-set lower bound from a `k`-coloring: if `G` is `k`-colorable and
`k * (n - 1) < Fintype.card V`, then `G` contains an independent set of size `n`. -/
theorem exists_isNIndepSet_of_colorable [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    (hcol : G.Colorable k) (hn : k * (n - 1) < Fintype.card V) :
    ∃ S : Finset V, G.IsNIndepSet n S := by
  classical
  cases n with
  | zero => exact ⟨∅, ⟨by simp, Finset.card_empty⟩⟩
  | succ m =>
    obtain ⟨C⟩ := hcol
    have hsum : ∑ c : Fin k, #(Finset.univ.filter fun v : V ↦ C v = c) = Fintype.card V := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    obtain ⟨c, _, hc⟩ := Finset.exists_lt_of_sum_lt (by simpa [hsum] using hn :
      ∑ _c : Fin k, m < ∑ c : Fin k, #(Finset.univ.filter fun v : V ↦ C v = c))
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
    exact ⟨S, ⟨fun a ha b hb _ hadj ↦ C.valid hadj
      ((Finset.mem_filter.mp (hSsub ha)).2.trans (Finset.mem_filter.mp (hSsub hb)).2.symm), hScard⟩⟩

end IndepBound

end SimpleGraph

-- ===== Basic.lean =====

/-!
# Erdős Problem 617, r = 6: basic counting

We work with a simple graph `G` on a type `V` and count edges inside finite vertex sets.
All edge counts are *doubled*: `P G W` is the number of ordered adjacent pairs in `W`,
that is twice the number of edges of `G[W]`. This avoids division throughout.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbours of `v` in `W`. -/
def dg (v : V) (W : Finset V) : ℕ := ∑ w ∈ W, if G.Adj v w then 1 else 0

/-- Number of ordered adjacent pairs `(a, b)` with `a ∈ A`, `b ∈ B`. -/
def cr (A B : Finset V) : ℕ := ∑ a ∈ A, dg G a B

/-- Twice the number of edges inside `W`. -/
def P (W : Finset V) : ℕ := cr G W W

/-- `S` is independent. -/
def Indep (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y

/-- `S` is a clique. -/
def Clq (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

/-- Every independent subset of `W` has at most `s` elements. -/
def AlphaLe (W : Finset V) (s : ℕ) : Prop := ∀ S ⊆ W, Indep G S → S.card ≤ s

/-- `W` contains a clique on six vertices. -/
def HasK6 (W : Finset V) : Prop := ∃ B ⊆ W, B.card = 6 ∧ Clq G B

/-- Every seven vertices of `W` span at most sixteen edges. -/
def Adm (W : Finset V) : Prop := ∀ S ⊆ W, S.card = 7 → P G S ≤ 32

variable {G}

/-! ### Degrees -/

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

lemma dg_union {v : V} {A B : Finset V} (h : Disjoint A B) :
    dg G v (A ∪ B) = dg G v A + dg G v B := by
  unfold dg; rw [Finset.sum_union h]

lemma dg_le_card (v : V) (W : Finset V) : dg G v W ≤ W.card := by
  rw [dg_eq_card]; exact Finset.card_filter_le _ _

lemma dg_mono {v : V} {A B : Finset V} (h : A ⊆ B) : dg G v A ≤ dg G v B := by
  rw [dg_eq_card, dg_eq_card]; exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma dg_singleton (v w : V) : dg G v {w} = if G.Adj v w then 1 else 0 := by
  unfold dg; rw [Finset.sum_singleton]

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

lemma dg_le_card_erase {v : V} {W : Finset V} (hv : v ∈ W) : dg G v W ≤ W.card - 1 := by
  rw [← dg_erase_self, ← Finset.card_erase_of_mem hv]; exact dg_le_card _ _

lemma dg_eq_card_of_clq {v : V} {W : Finset V} (h : ∀ w ∈ W, G.Adj v w) : dg G v W = W.card := by
  rw [dg_eq_card, Finset.filter_true_of_mem h]

lemma dg_eq_zero_of {v : V} {W : Finset V} (h : ∀ w ∈ W, ¬ G.Adj v w) : dg G v W = 0 := by
  unfold dg; exact Finset.sum_eq_zero (fun w hw => by simp [h w hw])

/-- non-neighbours of `v` in `W`, other than `v` itself -/
lemma card_eq_dg_add_nonnbrs (v : V) (W : Finset V) (hv : v ∈ W) :
    W.card = 1 + dg G v W + ((W.erase v).filter (fun w => ¬ G.Adj v w)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := W.erase v) (p := G.Adj v)
  rw [Finset.card_erase_of_mem hv] at h1
  rw [dg_eq_card, ← dg_eq_card, ← dg_erase_self, dg_eq_card]
  have : 1 ≤ W.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-! ### Cross counts -/

lemma cr_symm (A B : Finset V) : cr G A B = cr G B A := by
  unfold cr dg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  simp [G.adj_comm]

lemma cr_union_left {A B C : Finset V} (h : Disjoint A B) :
    cr G (A ∪ B) C = cr G A C + cr G B C := by
  unfold cr; rw [Finset.sum_union h]

lemma cr_union_right {A B C : Finset V} (h : Disjoint B C) :
    cr G A (B ∪ C) = cr G A B + cr G A C := by
  unfold cr; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => dg_union h)

lemma cr_le (A B : Finset V) : cr G A B ≤ A.card * B.card := by
  unfold cr
  calc ∑ a ∈ A, dg G a B ≤ ∑ _a ∈ A, B.card := Finset.sum_le_sum (fun a _ => dg_le_card a B)
    _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]

lemma cr_singleton_left (v : V) (B : Finset V) : cr G {v} B = dg G v B := by
  simp [cr]

lemma cr_mono_right {A B C : Finset V} (h : B ⊆ C) : cr G A B ≤ cr G A C :=
  Finset.sum_le_sum (fun a _ => dg_mono h)

lemma cr_mono_left {A B C : Finset V} (h : A ⊆ B) : cr G A C ≤ cr G B C :=
  Finset.sum_le_sum_of_subset h

/-! ### Doubled edge counts -/

lemma P_union {A B : Finset V} (h : Disjoint A B) :
    P G (A ∪ B) = P G A + P G B + 2 * cr G A B := by
  unfold P
  rw [cr_union_left h, cr_union_right h, cr_union_right h, cr_symm B A]
  ring

lemma P_empty : P G (∅ : Finset V) = 0 := by simp [P, cr]

lemma P_singleton (v : V) : P G {v} = 0 := by
  simp [P, cr, dg]

lemma P_insert {v : V} {W : Finset V} (hv : v ∉ W) : P G (insert v W) = P G W + 2 * dg G v W := by
  rw [Finset.insert_eq, P_union (Finset.disjoint_singleton_left.mpr hv), P_singleton,
    cr_singleton_left]
  ring

lemma P_even (W : Finset V) : Even (P G W) := by
  induction W using Finset.induction_on with
  | empty => simp [P_empty]
  | insert v W hv ih =>
    rw [P_insert hv]; exact ih.add (even_two_mul _)

lemma P_le (W : Finset V) : P G W ≤ W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W ≤ ∑ _a ∈ W, (W.card - 1) :=
        Finset.sum_le_sum (fun a ha => dg_le_card_erase ha)
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma P_mono {A B : Finset V} (h : A ⊆ B) : P G A ≤ P G B := by
  have := P_union (G := G) (Finset.disjoint_sdiff : Disjoint A (B \ A))
  rw [Finset.union_sdiff_of_subset h] at this
  omega

lemma P_eq_sum (W : Finset V) : P G W = ∑ v ∈ W, dg G v W := rfl

lemma P_of_clq {W : Finset V} (h : Clq G W) : P G W = W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W = ∑ _a ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [← dg_erase_self, dg_eq_card_of_clq, Finset.card_erase_of_mem ha]
        intro w hw
        exact h a ha w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma P_of_indep {W : Finset V} (h : Indep G W) : P G W = 0 := by
  unfold P cr
  refine Finset.sum_eq_zero (fun a ha => ?_)
  refine Finset.sum_eq_zero (fun b hb => ?_)
  by_cases hab : a = b
  · subst hab; simp
  · simp [h a ha b hb hab]

/-! ### Monotonicity of the structural predicates -/

lemma Indep.mono {S T : Finset V} (h : Indep G T) (hST : S ⊆ T) : Indep G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma Clq.mono {S T : Finset V} (h : Clq G T) (hST : S ⊆ T) : Clq G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma AlphaLe.mono {W W' : Finset V} {s : ℕ} (h : AlphaLe G W s) (hW : W' ⊆ W) :
    AlphaLe G W' s :=
  fun S hS hI => h S (hS.trans hW) hI

lemma AlphaLe.weaken {W : Finset V} {s t : ℕ} (h : AlphaLe G W s) (hst : s ≤ t) :
    AlphaLe G W t :=
  fun S hS hI => (h S hS hI).trans hst

lemma HasK6.mono {W W' : Finset V} (h : HasK6 G W') (hW : W' ⊆ W) : HasK6 G W := by
  obtain ⟨B, hB, hc, hq⟩ := h
  exact ⟨B, hB.trans hW, hc, hq⟩

lemma Adm.mono {W W' : Finset V} (h : Adm G W) (hW : W' ⊆ W) : Adm G W' :=
  fun S hS hc => h S (hS.trans hW) hc

lemma hasK6_of_clq {W B : Finset V} (hB : B ⊆ W) (hc : 6 ≤ B.card) (hq : Clq G B) :
    HasK6 G W := by
  obtain ⟨B', hB', hc'⟩ := Finset.exists_subset_card_eq hc
  exact ⟨B', hB'.trans hB, hc', hq.mono hB'⟩

lemma indep_insert {v : V} {S : Finset V} (hS : Indep G S) (hv : ∀ x ∈ S, ¬ G.Adj v x) :
    Indep G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy
  · exact fun h => hv x hx h.symm
  · exact hS x hx y hy hxy

lemma clq_insert {v : V} {S : Finset V} (hS : Clq G S) (hv : ∀ x ∈ S, x ≠ v → G.Adj v x) :
    Clq G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy (Ne.symm hxy)
  · exact (hv x hx hxy).symm
  · exact hS x hx y hy hxy

/-- A seven-vertex admissible set is not a clique; more precisely the clique `B` of size six
absorbs at most one neighbour of any outside vertex. -/
lemma Adm.dg_clq6_le_one {W B : Finset V} (hA : Adm G W) (hBW : B ⊆ W) (hB : B.card = 6)
    (hq : Clq G B) {x : V} (hx : x ∈ W) (hxB : x ∉ B) : dg G x B ≤ 1 := by
  have h7 : (insert x B).card = 7 := by rw [Finset.card_insert_of_notMem hxB, hB]
  have hsub : insert x B ⊆ W := Finset.insert_subset hx hBW
  have := hA _ hsub h7
  rw [P_insert hxB, P_of_clq hq, hB] at this
  omega

end Erdos617

-- ===== Tools.lean =====

/-!
# Erdős Problem 617, r = 6: general tools

Averaging, the split of a vertex set around one vertex, clique peeling, cover arguments and the
terminal lemma of Sneiderman's proof, all stated for doubled edge counts `P`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Averaging -/

/-- Deleting a vertex of maximum degree. -/
lemma exists_erase_le {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, P G (W.erase v) * W.card + 2 * P G W ≤ P G W * W.card := by
  obtain ⟨v, hv, hmax⟩ := W.exists_max_image (fun x => dg G x W) hW
  refine ⟨v, hv, ?_⟩
  have hsplit : P G W = P G (W.erase v) + 2 * dg G v (W.erase v) := by
    rw [← P_insert (Finset.notMem_erase v W), Finset.insert_erase hv]
  rw [dg_erase_self] at hsplit
  have hsum : P G W ≤ W.card * dg G v W := by
    rw [P_eq_sum]
    calc ∑ x ∈ W, dg G x W ≤ ∑ _x ∈ W, dg G v W := Finset.sum_le_sum (fun x hx => hmax x hx)
      _ = W.card * dg G v W := by rw [Finset.sum_const, smul_eq_mul]
  nlinarith

/-- Some `q`-subset of `W` carries at most the average share of the edges. -/
lemma exists_subset_avg (W : Finset V) (q : ℕ) (hq : q ≤ W.card) :
    ∃ S ⊆ W, S.card = q ∧
      P G S * (W.card * (W.card - 1)) ≤ P G W * (q * (q - 1)) := by
  induction h : W.card - q generalizing q with
  | zero =>
    have : q = W.card := by omega
    subst this
    exact ⟨W, subset_rfl, rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨S', hS'W, hS'c, hS'⟩ := ih (q + 1) (by omega) (by omega)
    have hne : S'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv, hle⟩ := exists_erase_le (G := G) hne
    refine ⟨S'.erase v, (Finset.erase_subset _ _).trans hS'W, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hv, hS'c]; rfl
    · rw [hS'c] at hle
      have hq1 : q + 1 - 1 = q := by omega
      rw [hq1] at hS'
      -- P(S) (q+1) + 2 P(S') ≤ P(S') (q+1), and P(S') n(n-1) ≤ P(W) (q+1) q
      set n := W.card * (W.card - 1)
      set a := P G (S'.erase v)
      set b := P G S'
      set c := P G W
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · subst hq0
        have h0 : a + 2 * b ≤ b := by simpa using hle
        have ha : a = 0 := by omega
        simp [ha]
      · have h1 : a * (q + 1) * n + 2 * b * n ≤ b * n * (q + 1) := by nlinarith
        have h2 : b * n * (q + 1) ≤ c * ((q + 1) * q) * (q + 1) := by nlinarith
        have h3 : a * n * (q + 1) ≤ c * (q * (q - 1)) * (q + 1) := by
          have : b * n * (q + 1) = b * n * (q - 1) + 2 * b * n := by
            rcases q with _ | q
            · omega
            · simp; ring
          have h4 : b * n * (q - 1) ≤ c * ((q + 1) * q) * (q - 1) := by
            have := Nat.mul_le_mul_right (q - 1) hS'
            linarith
          have : c * ((q + 1) * q) * (q - 1) = c * (q * (q - 1)) * (q + 1) := by ring
          nlinarith
        exact Nat.le_of_mul_le_mul_right h3 (by omega)

/-! ### Splitting a vertex set around one vertex -/

/-- Neighbours of `v` in `W`. -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (W : Finset V) : Finset V :=
  (W.erase v).filter (G.Adj v)

/-- Non-neighbours of `v` in `W`, other than `v`. -/
def nn (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (W : Finset V) : Finset V :=
  (W.erase v).filter (fun w => ¬ G.Adj v w)

lemma nb_subset (v : V) (W : Finset V) : nb G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma nn_subset (v : V) (W : Finset V) : nn G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma mem_nb {v x : V} {W : Finset V} : x ∈ nb G v W ↔ x ∈ W ∧ G.Adj v x := by
  unfold nb; rw [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨fun e => by subst e; exact G.irrefl h', h⟩, h'⟩

lemma mem_nn {v x : V} {W : Finset V} : x ∈ nn G v W ↔ x ∈ W ∧ x ≠ v ∧ ¬ G.Adj v x := by
  unfold nn; rw [Finset.mem_filter, Finset.mem_erase]; tauto

lemma v_not_mem_nb (v : V) (W : Finset V) : v ∉ nb G v W := by
  rw [mem_nb]; exact fun h => G.irrefl h.2

lemma v_not_mem_nn (v : V) (W : Finset V) : v ∉ nn G v W := by
  rw [mem_nn]; exact fun h => h.2.1 rfl

lemma disjoint_nb_nn (v : V) (W : Finset V) : Disjoint (nb G v W) (nn G v W) := by
  rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_nb] at h1; rw [mem_nn] at h2; exact h2.2.2 h1.2

lemma card_nb (v : V) (W : Finset V) : (nb G v W).card = dg G v W := by
  rw [← dg_erase_self, dg_eq_card]; rfl

lemma split_eq {v : V} {W : Finset V} (hv : v ∈ W) :
    W = insert v (nb G v W ∪ nn G v W) := by
  ext x
  rw [Finset.mem_insert, Finset.mem_union, mem_nb, mem_nn]
  constructor
  · intro hx
    by_cases h : x = v
    · left; exact h
    · right; by_cases ha : G.Adj v x
      · left; exact ⟨hx, ha⟩
      · right; exact ⟨hx, h, ha⟩
  · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption

lemma card_split {v : V} {W : Finset V} (hv : v ∈ W) :
    W.card = 1 + dg G v W + (nn G v W).card := by
  conv_lhs => rw [split_eq (G := G) hv]
  rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint (disjoint_nb_nn v W), card_nb]
  · ring
  · rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩

lemma P_split {v : V} {W : Finset V} (hv : v ∈ W) :
    P G W = P G (nb G v W) + P G (nn G v W) + 2 * cr G (nb G v W) (nn G v W)
      + 2 * dg G v W := by
  conv_lhs => rw [split_eq (G := G) hv]
  have hvn : v ∉ nb G v W ∪ nn G v W := by
    rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩
  rw [P_insert hvn, P_union (disjoint_nb_nn v W), dg_union (disjoint_nb_nn v W)]
  have h1 : dg G v (nb G v W) = dg G v W := by
    rw [dg_eq_card, Finset.filter_true_of_mem (fun x hx => (mem_nb.mp hx).2), card_nb]
  have h2 : dg G v (nn G v W) = 0 := dg_eq_zero_of (fun x hx => (mem_nn.mp hx).2.2)
  rw [h1, h2]; ring

lemma dg_split {v x : V} {W : Finset V} (hv : v ∈ W) (hx : x ∈ nb G v W) :
    dg G x W = 1 + dg G x (nb G v W) + dg G x (nn G v W) := by
  conv_lhs => rw [split_eq (G := G) hv]
  have hvn : v ∉ nb G v W ∪ nn G v W := by
    rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩
  unfold dg
  rw [Finset.sum_insert hvn, Finset.sum_union (disjoint_nb_nn v W)]
  have : G.Adj x v := (mem_nb.mp hx).2.symm
  simp [this]; ring

/-- Summing the minimum degree over the neighbourhood. -/
lemma mindeg_sum {v : V} {W : Finset V} {d : ℕ} (hv : v ∈ W) (hmin : ∀ x ∈ W, d ≤ dg G x W) :
    dg G v W * d ≤ dg G v W + P G (nb G v W) + cr G (nb G v W) (nn G v W) := by
  have : ∑ x ∈ nb G v W, d ≤ ∑ x ∈ nb G v W,
      (1 + dg G x (nb G v W) + dg G x (nn G v W)) := by
    refine Finset.sum_le_sum (fun x hx => ?_)
    rw [← dg_split hv hx]; exact hmin x (nb_subset v W hx)
  rw [Finset.sum_const, smul_eq_mul, card_nb, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, card_nb] at this
  unfold P cr; simpa using this

lemma alpha_nn {v : V} {W : Finset V} {s : ℕ} (hv : v ∈ W) (h : AlphaLe G W (s + 1)) :
    AlphaLe G (nn G v W) s := by
  intro S hS hI
  have hvS : v ∉ S := fun hvS => v_not_mem_nn v W (hS hvS)
  have := h (insert v S) (Finset.insert_subset hv (hS.trans (nn_subset v W)))
    (indep_insert hI (fun x hx => (mem_nn.mp (hS hx)).2.2))
  rw [Finset.card_insert_of_notMem hvS] at this; omega

/-- Existence of a minimum-degree vertex. -/
lemma exists_mindeg {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, ∀ x ∈ W, dg G v W ≤ dg G x W :=
  W.exists_min_image (fun x => dg G x W) hW

/-- The doubled edge count bounds the minimum degree. -/
lemma mindeg_le {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W) :
    W.card * dg G v W ≤ P G W := by
  rw [P_eq_sum]
  calc W.card * dg G v W = ∑ _x ∈ W, dg G v W := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ W, dg G x W := Finset.sum_le_sum hmin

/-- The two accounting inequalities, in doubled form: `P(N) ≤ d(d-1)` and
`P(N) + cr(N,U) ≥ d(d-1)`. Consequently `P W ≥ P U + 2d + d(d-1)`. -/
lemma accounting {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W) :
    P G (nn G v W) + 2 * dg G v W + dg G v W * (dg G v W - 1) ≤ P G W := by
  have h1 := mindeg_sum (G := G) hv hmin
  have h2 := P_le (G := G) (nb G v W)
  rw [card_nb] at h2
  rw [P_split (G := G) hv]
  set d := dg G v W
  have : d * d = d + d * (d - 1) := by
    rcases d with _ | d
    · simp
    · simp; ring
  omega

/-! ### Independence number two: non-neighbourhoods are cliques -/

lemma nn_clq {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2) : Clq G (nn G x U) := by
  intro y hy z hz hyz
  by_contra hadj
  have hy' := mem_nn.mp hy
  have hz' := mem_nn.mp hz
  have hI : Indep G {x, y, z} := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | exact hy'.2.2
      | exact hz'.2.2
      | exact fun h => hy'.2.2 h.symm
      | exact fun h => hz'.2.2 h.symm
      | exact hadj
      | exact fun h => hadj h.symm
  have hsub : ({x, y, z} : Finset V) ⊆ U := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hx
    · exact hy'.1
    · exact hz'.1
  have := hα _ hsub hI
  have hxy : x ≠ y := fun h => hy'.2.1 h.symm
  have hxz : x ≠ z := fun h => hz'.2.1 h.symm
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
    Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at this
  omega

lemma card_nn_le_five {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2)
    (hK : ¬ HasK6 G U) : (nn G x U).card ≤ 5 := by
  by_contra h
  exact hK (hasK6_of_clq (nn_subset x U) (by omega) (nn_clq hx hα))

lemma dg_ge_of_alpha2 {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2)
    (hK : ¬ HasK6 G U) : U.card ≤ dg G x U + 6 := by
  have := card_split (G := G) hx
  have := card_nn_le_five hx hα hK
  omega

lemma P_ge_of_alpha2 {U : Finset V} (hα : AlphaLe G U 2) (hK : ¬ HasK6 G U) :
    U.card * (U.card - 6) ≤ P G U := by
  rw [P_eq_sum]
  calc U.card * (U.card - 6) = ∑ _x ∈ U, (U.card - 6) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ U, dg G x U := Finset.sum_le_sum (fun x hx => by
        have := dg_ge_of_alpha2 hx hα hK; omega)

/-! ### Clique peeling -/

lemma peel_alpha {W B : Finset V} {s : ℕ} (hA : Adm G W) (hα : AlphaLe G W (s + 1)) (hs : s ≤ 4)
    (hBW : B ⊆ W) (hB : B.card = 6) (hq : Clq G B) : AlphaLe G (W \ B) s := by
  intro I hI hInd
  have hIW : I ⊆ W := hI.trans Finset.sdiff_subset
  have hIc : I.card ≤ s + 1 := hα I hIW hInd
  -- the vertices of B adjacent to some vertex of I
  set T := I.biUnion (fun x => B.filter (G.Adj x)) with hT
  have hTc : T.card ≤ I.card := by
    calc T.card ≤ ∑ x ∈ I, (B.filter (G.Adj x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ I, 1 := Finset.sum_le_sum (fun x hx => by
          rw [← dg_eq_card]
          exact hA.dg_clq6_le_one hBW hB hq (hIW hx) (Finset.mem_sdiff.mp (hI hx)).2)
      _ = I.card := by simp
  have hTB : T ⊆ B := Finset.biUnion_subset.mpr (fun x _ => Finset.filter_subset _ _)
  obtain ⟨b, hbB, hbT⟩ : ∃ b ∈ B, b ∉ T := by
    by_contra hcon
    push Not at hcon
    have : B ⊆ T := hcon
    have := Finset.card_le_card this
    omega
  have hbI : b ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 hbB
  have hInd' : Indep G (insert b I) := by
    refine indep_insert hInd (fun x hx hadj => hbT ?_)
    rw [hT, Finset.mem_biUnion]
    exact ⟨x, hx, Finset.mem_filter.mpr ⟨hbB, hadj.symm⟩⟩
  have := hα _ (Finset.insert_subset (hBW hbB) hIW) hInd'
  rw [Finset.card_insert_of_notMem hbI] at this
  omega

lemma peel_P {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 6) (hq : Clq G B) :
    P G (W \ B) + 30 ≤ P G W := by
  have := P_union (G := G) (Finset.disjoint_sdiff : Disjoint B (W \ B))
  rw [Finset.union_sdiff_of_subset hBW, P_of_clq hq, hB] at this
  omega

lemma peel_card {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 6) :
    (W \ B).card + 6 = W.card := by
  have := Finset.card_sdiff_add_card_eq_card hBW
  omega

/-! ### Seven-set caps -/

/-- If `v` has six neighbours in an admissible set, they span at most ten edges. -/
lemma local_cap {v : V} {W : Finset V} (hA : Adm G W) (hv : v ∈ W) (hd : dg G v W = 6) :
    P G (nb G v W) ≤ 20 := by
  have hvn := v_not_mem_nb (G := G) v W
  have h7 : (insert v (nb G v W)).card = 7 := by
    rw [Finset.card_insert_of_notMem hvn, card_nb, hd]
  have := hA _ (Finset.insert_subset hv (nb_subset v W)) h7
  rw [P_insert hvn] at this
  have : dg G v (nb G v W) = 6 := by
    rw [dg_eq_card, Finset.filter_true_of_mem (fun x hx => (mem_nb.mp hx).2), card_nb, hd]
  omega

/-! ### Cover arguments -/

/-- Two non-adjacent vertices outside `U`, in a set with independence number three and no `K6`:
their neighbourhoods miss at most five vertices of `U`, and at most four if a third vertex is
non-adjacent to both. -/
lemma cover_two {W U : Finset V} {a a' : V} (hUW : U ⊆ W) (ha : a ∈ W) (ha' : a' ∈ W)
    (haU : a ∉ U) (ha'U : a' ∉ U) (hne : a ≠ a') (hnadj : ¬ G.Adj a a')
    (hα : AlphaLe G W 3) (hK : ¬ HasK6 G W) :
    U.card ≤ dg G a U + dg G a' U + 5 := by
  obtain ⟨T, hT⟩ : ∃ T, T = U.filter (fun u => ¬ G.Adj a u ∧ ¬ G.Adj a' u) := ⟨_, rfl⟩
  have hTq : Clq G T := by
    intro y hy z hz hyz
    by_contra hadj
    rw [hT, Finset.mem_filter] at hy hz
    have hI : Indep G {a, a', y, z} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact hnadj
        | exact fun h => hnadj h.symm
        | exact hy.2.1 | exact hy.2.2 | exact hz.2.1 | exact hz.2.2
        | exact fun h => hy.2.1 h.symm | exact fun h => hy.2.2 h.symm
        | exact fun h => hz.2.1 h.symm | exact fun h => hz.2.2 h.symm
        | exact hadj | exact fun h => hadj h.symm
    have hsub : ({a, a', y, z} : Finset V) ⊆ W := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ha
      · exact ha'
      · exact hUW hy.1
      · exact hUW hz.1
    have := hα _ hsub hI
    have hay : a ≠ y := fun h => haU (h ▸ hy.1)
    have haz : a ≠ z := fun h => haU (h ▸ hz.1)
    have ha'y : a' ≠ y := fun h => ha'U (h ▸ hy.1)
    have ha'z : a' ≠ z := fun h => ha'U (h ▸ hz.1)
    rw [Finset.card_insert_of_notMem (by simp [hne, hay, haz]),
      Finset.card_insert_of_notMem (by simp [ha'y, ha'z]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at this
    omega
  have hT5 : T.card ≤ 5 := by
    by_contra h
    exact hK (hasK6_of_clq ((hT ▸ Finset.filter_subset _ _).trans hUW) (by omega) hTq)
  have hcov : U ⊆ U.filter (G.Adj a) ∪ U.filter (G.Adj a') ∪ T := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : G.Adj a u
    · left; left; exact ⟨hu, h1⟩
    · by_cases h2 : G.Adj a' u
      · left; right; exact ⟨hu, h2⟩
      · right; rw [hT, Finset.mem_filter]; exact ⟨hu, h1, h2⟩
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (U.filter (G.Adj a) ∪ U.filter (G.Adj a')) T
  have := Finset.card_union_le (U.filter (G.Adj a)) (U.filter (G.Adj a'))
  rw [dg_eq_card, dg_eq_card]
  omega

/-- Three pairwise non-adjacent vertices outside `U` dominate `U` when the independence number
is at most three. -/
lemma cover_three {W U : Finset V} {a b c : V} (hUW : U ⊆ W) (ha : a ∈ W) (hb : b ∈ W)
    (hc : c ∈ W) (haU : a ∉ U) (hbU : b ∉ U) (hcU : c ∉ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G W 3) :
    U.card ≤ dg G a U + dg G b U + dg G c U := by
  have hcov : U ⊆ U.filter (G.Adj a) ∪ U.filter (G.Adj b) ∪ U.filter (G.Adj c) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have n1 := h1 hu; have n2 := h2 hu; have n3 := h3 hu
    have hI : Indep G {a, b, c, u} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nab | exact nac | exact nbc | exact n1 | exact n2 | exact n3
        | exact fun h => nab h.symm | exact fun h => nac h.symm | exact fun h => nbc h.symm
        | exact fun h => n1 h.symm | exact fun h => n2 h.symm | exact fun h => n3 h.symm
    have hsub : ({a, b, c, u} : Finset V) ⊆ W := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hUW hu
    have := hα _ hsub hI
    have hau : a ≠ u := fun h => haU (h ▸ hu)
    have hbu : b ≠ u := fun h => hbU (h ▸ hu)
    have hcu : c ≠ u := fun h => hcU (h ▸ hu)
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, hau]),
      Finset.card_insert_of_notMem (by simp [hbc, hbu]),
      Finset.card_insert_of_notMem (by simp [hcu]), Finset.card_singleton] at this
    omega
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (U.filter (G.Adj a) ∪ U.filter (G.Adj b)) (U.filter (G.Adj c))
  have := Finset.card_union_le (U.filter (G.Adj a)) (U.filter (G.Adj b))
  rw [dg_eq_card, dg_eq_card, dg_eq_card]
  omega

/-- The strengthened two-vertex cover: if `b` is non-adjacent to both `a` and `c`, the
neighbourhoods of `a` and `c` miss at most four vertices of `U`. -/
lemma cover_two_strong {W U : Finset V} {a b c : V} (hUW : U ⊆ W) (ha : a ∈ W) (hb : b ∈ W)
    (hc : c ∈ W) (haU : a ∉ U) (hbU : b ∉ U) (hcU : c ∉ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G W 3)
    (hK : ¬ HasK6 G W) :
    U.card ≤ dg G a U + dg G c U + 4 := by
  obtain ⟨T, hT⟩ : ∃ T, T = U.filter (fun u => ¬ G.Adj a u ∧ ¬ G.Adj c u) := ⟨_, rfl⟩
  have hTb : ∀ u ∈ T, G.Adj b u := by
    intro u hu
    rw [hT, Finset.mem_filter] at hu
    by_contra hbu
    have hu3 := cover_three (U := {u}) (W := W) (Finset.singleton_subset_iff.mpr (hUW hu.1))
      ha hb hc (by simp; exact fun h => haU (h ▸ hu.1)) (by simp; exact fun h => hbU (h ▸ hu.1))
      (by simp; exact fun h => hcU (h ▸ hu.1)) hab hac hbc nab nac nbc hα
    rw [dg_singleton, dg_singleton, dg_singleton] at hu3
    simp [hu.2.1, hu.2.2, hbu] at hu3
  have hTq : Clq G T := by
    intro y hy z hz hyz
    by_contra hadj
    rw [hT, Finset.mem_filter] at hy hz
    have hI : Indep G {a, c, y, z} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nac
        | exact fun h => nac h.symm
        | exact hy.2.1 | exact hy.2.2 | exact hz.2.1 | exact hz.2.2
        | exact fun h => hy.2.1 h.symm | exact fun h => hy.2.2 h.symm
        | exact fun h => hz.2.1 h.symm | exact fun h => hz.2.2 h.symm
        | exact hadj | exact fun h => hadj h.symm
    have hsub : ({a, c, y, z} : Finset V) ⊆ W := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ha
      · exact hc
      · exact hUW hy.1
      · exact hUW hz.1
    have := hα _ hsub hI
    have hay : a ≠ y := fun h => haU (h ▸ hy.1)
    have haz : a ≠ z := fun h => haU (h ▸ hz.1)
    have hcy : c ≠ y := fun h => hcU (h ▸ hy.1)
    have hcz : c ≠ z := fun h => hcU (h ▸ hz.1)
    rw [Finset.card_insert_of_notMem (by simp [hac, hay, haz]),
      Finset.card_insert_of_notMem (by simp [hcy, hcz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at this
    omega
  have hbT : b ∉ T := fun h => hbU (Finset.mem_filter.mp (hT ▸ h)).1
  have hT4 : T.card ≤ 4 := by
    by_contra h
    have hq : Clq G (insert b T) := clq_insert hTq (fun x hx _ => hTb x hx)
    have hsub : insert b T ⊆ W := Finset.insert_subset hb ((hT ▸ Finset.filter_subset _ _).trans hUW)
    exact hK (hasK6_of_clq hsub (by rw [Finset.card_insert_of_notMem hbT]; omega) hq)
  have hcov : U ⊆ U.filter (G.Adj a) ∪ U.filter (G.Adj c) ∪ T := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : G.Adj a u
    · left; left; exact ⟨hu, h1⟩
    · by_cases h2 : G.Adj c u
      · left; right; exact ⟨hu, h2⟩
      · right; rw [hT, Finset.mem_filter]; exact ⟨hu, h1, h2⟩
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (U.filter (G.Adj a) ∪ U.filter (G.Adj c)) T
  have := Finset.card_union_le (U.filter (G.Adj a)) (U.filter (G.Adj c))
  rw [dg_eq_card, dg_eq_card]
  omega

end Erdos617

-- ===== Pairs.lean =====

/-!
# Erdős Problem 617, r = 6: pair decompositions and the small lemmas

* `terminal`: the terminal-complement lemma (Sneiderman, Lemma 2.7), in the colour graph.
* `P_ge_58`: an eleven-vertex set with independence number two and no `K6` spans at least 29
  edges. This replaces the appeal to Brouwer's (Kang–Pikhurko's) bound in the 18-vertex lemma.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Splitting off two vertices -/

/-- The set `N` without `p` and `q`. -/
def rest2 (N : Finset V) (p q : V) : Finset V := (N.erase p).erase q

lemma rest2_eq {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    N = insert p (insert q (rest2 N p q)) := by
  unfold rest2
  rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩), Finset.insert_erase hp]

lemma p_not_mem_rest2 (N : Finset V) (p q : V) : p ∉ rest2 N p q := by
  unfold rest2; simp

lemma q_not_mem_rest2 (N : Finset V) (p q : V) : q ∉ rest2 N p q := by
  unfold rest2; simp

lemma rest2_subset (N : Finset V) (p q : V) : rest2 N p q ⊆ N :=
  (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

lemma card_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    (rest2 N p q).card + 2 = N.card := by
  have h := rest2_eq hp hq hpq
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_rhs => rw [h]
  rw [Finset.card_insert_of_notMem hpn, Finset.card_insert_of_notMem (q_not_mem_rest2 N p q)]

lemma sum_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) (f : V → ℕ) :
    ∑ x ∈ N, f x = f p + f q + ∑ x ∈ rest2 N p q, f x := by
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_lhs => rw [rest2_eq hp hq hpq]
  rw [Finset.sum_insert hpn, Finset.sum_insert (q_not_mem_rest2 N p q)]; ring

lemma ind (b : Prop) [Decidable b] : (if b then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega

lemma dg_rest2 {N : Finset V} {p q x : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    dg G x N = (if G.Adj x p then 1 else 0) + (if G.Adj x q then 1 else 0)
      + dg G x (rest2 N p q) := by
  unfold dg; exact sum_rest2 hp hq hpq _

lemma P_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    P G N = P G (rest2 N p q) + 2 * (dg G p (rest2 N p q) + dg G q (rest2 N p q))
      + 2 * (if G.Adj p q then 1 else 0) := by
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_lhs => rw [rest2_eq hp hq hpq]
  rw [P_insert hpn, P_insert (q_not_mem_rest2 N p q)]
  unfold dg; rw [Finset.sum_insert (q_not_mem_rest2 N p q)]; ring

lemma cr_rest2_N {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    cr G (rest2 N p q) N = P G (rest2 N p q) + dg G p (rest2 N p q) + dg G q (rest2 N p q) := by
  have h1 : ({p, q} : Finset V) ∪ rest2 N p q = N := by
    ext x
    by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp_all [rest2]
  have hdis : Disjoint ({p, q} : Finset V) (rest2 N p q) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨p_not_mem_rest2 N p q, q_not_mem_rest2 N p q⟩
  set R := rest2 N p q
  have h2 : cr G R N = cr G R ({p, q} ∪ R) := by rw [h1]
  rw [h2, cr_union_right hdis, cr_symm R {p, q}]
  have : cr G ({p, q} : Finset V) R = dg G p R + dg G q R := by
    unfold cr; rw [Finset.sum_insert (by simpa using hpq), Finset.sum_singleton]
  rw [this]; unfold P; ring

/-- A vertex with fewer neighbours in `O` than `|O|` has a non-neighbour there. -/
lemma exists_nonadj {v : V} {O : Finset V} (h : dg G v O < O.card) : ∃ r ∈ O, ¬ G.Adj v r := by
  by_contra hcon
  push Not at hcon
  rw [dg_eq_card_of_clq hcon] at h
  omega

lemma exists_nonadj_pair {S : Finset V} (h : ¬ Clq G S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
  unfold Clq at h; push Not at h
  obtain ⟨a, ha, b, hb, hab, h⟩ := h
  exact ⟨a, ha, b, hb, hab, h⟩

lemma clq_of_P {S : Finset V} (h : S.card * (S.card - 1) ≤ P G S) : Clq G S := by
  intro x hx y hy hxy
  by_contra hadj
  have hP := P_rest2 (G := G) hx hy hxy
  have h1 := P_le (G := G) (rest2 S x y)
  have h2 := card_rest2 hx hy hxy
  have h3 := dg_le_card (G := G) x (rest2 S x y)
  have h4 := dg_le_card (G := G) y (rest2 S x y)
  simp [hadj] at hP
  set k := (rest2 S x y).card
  have : S.card = k + 2 := by omega
  rw [this] at h
  have : (k + 2) * (k + 2 - 1) = k * (k - 1) + 4 * k + 2 := by
    rcases k with _ | k
    · simp
    · simp; ring
  nlinarith

/-- Two non-adjacent vertices in a set with independence number two dominate the rest. -/
lemma cover_two_alpha2 {S A : Finset V} {b c : V} (hAS : A ⊆ S) (hb : b ∈ S) (hc : c ∈ S)
    (hbA : b ∉ A) (hcA : c ∉ A) (hbc : b ≠ c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G S 2) :
    A.card ≤ dg G b A + dg G c A := by
  have hcov : A ⊆ A.filter (G.Adj b) ∪ A.filter (G.Adj c) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have n1 := h1 ha; have n2 := h2 ha
    have hI : Indep G {b, c, a} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nbc | exact n1 | exact n2
        | exact fun h => nbc h.symm | exact fun h => n1 h.symm | exact fun h => n2 h.symm
    have hsub : ({b, c, a} : Finset V) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hb
      · exact hc
      · exact hAS ha
    have := hα _ hsub hI
    have hba : b ≠ a := fun h => hbA (h ▸ ha)
    have hca : c ≠ a := fun h => hcA (h ▸ ha)
    rw [Finset.card_insert_of_notMem (by simp [hbc, hba]),
      Finset.card_insert_of_notMem (by simp [hca]), Finset.card_singleton] at this
    omega
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (A.filter (G.Adj b)) (A.filter (G.Adj c))
  rw [dg_eq_card, dg_eq_card]
  omega

/-! ### The terminal lemma -/

/-- Sneiderman's Lemma 2.7, in the colour graph: in an admissible set with independence number
two and no `K6`, no vertex has exactly five non-neighbours and at least seven neighbours. -/
lemma terminal {C : Finset V} (hA : Adm G C) (hα : AlphaLe G C 2) (hK : ¬ HasK6 G C)
    {w : V} (hw : w ∈ C) (h5 : (nn G w C).card = 5) (h7 : 7 ≤ dg G w C) : False := by
  set A := nn G w C with hAdef
  set B := nb G w C with hBdef
  have hAq : Clq G A := nn_clq hw hα
  have hPA : P G A = 20 := by rw [P_of_clq hAq, h5]
  have hAC : A ⊆ C := nn_subset w C
  have hBC : B ⊆ C := nb_subset w C
  have hdisj : Disjoint B A := disjoint_nb_nn w C
  -- (i) the seven-set cap
  have cap : ∀ b ∈ B, ∀ c ∈ B, b ≠ c →
      dg G b A + dg G c A + (if G.Adj b c then 1 else 0) ≤ 6 := by
    intro b hb c hc hbc
    have hbA : b ∉ A := Finset.disjoint_left.mp hdisj hb
    have hcA : c ∉ A := Finset.disjoint_left.mp hdisj hc
    have hbn : b ∉ insert c A := by
      rw [Finset.mem_insert, not_or]; exact ⟨hbc, hbA⟩
    have hcard : (insert b (insert c A)).card = 7 := by
      rw [Finset.card_insert_of_notMem hbn, Finset.card_insert_of_notMem hcA, h5]
    have hsub : insert b (insert c A) ⊆ C :=
      Finset.insert_subset (hBC hb) (Finset.insert_subset (hBC hc) hAC)
    have := hA _ hsub hcard
    rw [P_insert hbn, P_insert hcA, hPA] at this
    have : dg G b (insert c A) = (if G.Adj b c then 1 else 0) + dg G b A := by
      unfold dg; rw [Finset.sum_insert hcA]
    omega
  -- (ii) non-adjacent pairs of `B` dominate `A`
  have dom : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ¬ G.Adj b c → 5 ≤ dg G b A + dg G c A := by
    intro b hb c hc hbc nbc
    have := cover_two_alpha2 hAC (hBC hb) (hBC hc) (Finset.disjoint_left.mp hdisj hb)
      (Finset.disjoint_left.mp hdisj hc) hbc nbc hα
    omega
  set D := B.filter (fun b => 3 ≤ dg G b A)
  set E := B.filter (fun b => ¬ 3 ≤ dg G b A)
  have hDE : D.card + E.card = B.card := Finset.card_filter_add_card_filter_not _
  have hDind : Indep G D := by
    intro b hb c hc hbc hadj
    rw [Finset.mem_filter] at hb hc
    have := cap b hb.1 c hc.1 hbc
    simp [hadj] at this; omega
  have hD2 : D.card ≤ 2 := hα D ((Finset.filter_subset _ _).trans hBC) hDind
  have hEq : Clq G E := by
    intro b hb c hc hbc
    rw [Finset.mem_filter] at hb hc
    by_contra nbc
    have := dom b hb.1 c hc.1 hbc nbc
    omega
  have hwE : w ∉ E := fun h => v_not_mem_nb w C ((Finset.filter_subset _ _) h)
  have hBc : B.card = dg G w C := card_nb w C
  have hq : Clq G (insert w E) :=
    clq_insert hEq (fun x hx _ => (mem_nb.mp ((Finset.filter_subset _ _) hx)).2)
  have hsub : insert w E ⊆ C := Finset.insert_subset hw ((Finset.filter_subset _ _).trans hBC)
  exact hK (hasK6_of_clq hsub (by rw [Finset.card_insert_of_notMem hwE]; omega) hq)

/-! ### Eleven vertices with independence number two -/

/-- An eleven-vertex set with independence number two and no `K6` spans at least 29 edges. -/
lemma P_ge_58 {U : Finset V} (hU : U.card = 11) (hα : AlphaLe G U 2) (hK : ¬ HasK6 G U) :
    58 ≤ P G U := by
  have hdeg : ∀ x ∈ U, 5 ≤ dg G x U := by
    intro x hx; have := dg_ge_of_alpha2 hx hα hK; omega
  by_cases hex : ∃ x ∈ U, dg G x U = 5
  swap
  · push Not at hex
    have : ∀ x ∈ U, 6 ≤ dg G x U := fun x hx => by
      have := hdeg x hx; have := hex x hx; omega
    rw [P_eq_sum]
    calc 58 ≤ ∑ _x ∈ U, 6 := by rw [Finset.sum_const, smul_eq_mul, hU]; omega
      _ ≤ ∑ x ∈ U, dg G x U := Finset.sum_le_sum this
  obtain ⟨x, hx, hx5⟩ := hex
  have hAc : (nn G x U).card = 5 := by have := card_split (G := G) hx; omega
  have hBc : (nb G x U).card = 5 := by rw [card_nb, hx5]
  have hAq : Clq G (nn G x U) := nn_clq hx hα
  have hPA : P G (nn G x U) = 20 := by rw [P_of_clq hAq, hAc]
  have hsplit := P_split (G := G) hx
  rw [hx5, hPA] at hsplit
  -- some pair of `(nb G x U)` is non-adjacent
  have hBnq : ¬ Clq G (nb G x U) := by
    intro hq
    have hq' : Clq G (insert x (nb G x U)) :=
      clq_insert hq (fun y hy _ => (mem_nb.mp hy).2)
    exact hK (hasK6_of_clq (Finset.insert_subset hx (nb_subset x U))
      (by rw [Finset.card_insert_of_notMem (v_not_mem_nb x U)]; omega) hq')
  obtain ⟨b, hb, c, hc, hbc, nbc⟩ := exists_nonadj_pair hBnq
  have hdisj : Disjoint (nb G x U) (nn G x U) := disjoint_nb_nn x U
  have hdom := cover_two_alpha2 (nn_subset x U) (nb_subset x U hb) (nb_subset x U hc)
    (Finset.disjoint_left.mp hdisj hb) (Finset.disjoint_left.mp hdisj hc) hbc nbc hα
  rw [hAc] at hdom
  have hOc : (rest2 (nb G x U) b c).card = 3 := by have := card_rest2 hb hc hbc; omega
  -- each other vertex of `(nb G x U)` has degree at least five
  have hO : ∀ o ∈ (rest2 (nb G x U) b c), 4 ≤ dg G o (nn G x U) + dg G o (nb G x U) := by
    intro o ho
    have hoB : o ∈ (nb G x U) := rest2_subset (nb G x U) b c ho
    have := dg_split (G := G) hx hoB
    have := hdeg o (nb_subset x U hoB)
    omega
  have hsumO : 4 * 3 ≤ ∑ o ∈ (rest2 (nb G x U) b c), (dg G o (nn G x U) + dg G o (nb G x U)) := by
    calc 4 * 3 = ∑ _o ∈ (rest2 (nb G x U) b c), 4 := by rw [Finset.sum_const, smul_eq_mul, hOc]
      _ ≤ ∑ o ∈ (rest2 (nb G x U) b c), (dg G o (nn G x U) + dg G o (nb G x U)) := Finset.sum_le_sum hO
  rw [Finset.sum_add_distrib] at hsumO
  -- `P (nb G x U) + 2 cr (nb G x U) (nn G x U)`
  have hPB := P_rest2 (G := G) hb hc hbc
  simp only [nbc, if_false, mul_zero, add_zero] at hPB
  have hcrBA : cr G (nb G x U) (nn G x U) = dg G b (nn G x U) + dg G c (nn G x U) + ∑ o ∈ (rest2 (nb G x U) b c), dg G o (nn G x U) := by
    unfold cr; exact sum_rest2 hb hc hbc _
  have hcrOB : ∑ o ∈ (rest2 (nb G x U) b c), dg G o (nb G x U) = P G (rest2 (nb G x U) b c) + dg G b (rest2 (nb G x U) b c) + dg G c (rest2 (nb G x U) b c) := by
    have := cr_rest2_N (G := G) hb hc hbc
    unfold cr at this; exact this
  have hPO := P_le (G := G) (rest2 (nb G x U) b c)
  rw [hOc] at hPO
  omega

end Erdos617

-- ===== Small.lean =====

/-!
# Erdős Problem 617, r = 6: the 18- and 19-vertex clique lemmas

* `P3`  (Sneiderman, Proposition 3.1): admissible, 18 vertices, `α ≤ 3`, at most 55 edges
  ⟹ `K6`.
* `Q19` (Sneiderman, Proposition 4.1): admissible, 19 vertices, `α ≤ 3`, at most 66 edges
  ⟹ `K6`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Five pairwise adjacent neighbours of `v` give a `K6`. -/
lemma k6_of_nb {W S : Finset V} {v : V} (hv : v ∈ W) (hS : S ⊆ nb G v W) (hc : 5 ≤ S.card)
    (hq : Clq G S) : HasK6 G W := by
  have hvS : v ∉ S := fun h => v_not_mem_nb v W (hS h)
  have hq' : Clq G (insert v S) := clq_insert hq (fun x hx _ => (mem_nb.mp (hS hx)).2)
  exact hasK6_of_clq (Finset.insert_subset hv (hS.trans (nb_subset v W)))
    (by rw [Finset.card_insert_of_notMem hvS]; omega) hq'

lemma all_adj_of_dg {v : V} {O : Finset V} (h : dg G v O = O.card) : ∀ r ∈ O, G.Adj v r := by
  intro r hr
  by_contra hn
  have h2 : dg G v O = dg G v (O.erase r) := by
    conv_lhs => rw [← Finset.insert_erase hr]
    unfold dg; rw [Finset.sum_insert (Finset.notMem_erase r O)]; simp [hn]
  have := dg_le_card (G := G) v (O.erase r)
  rw [Finset.card_erase_of_mem hr] at this
  have : 0 < O.card := Finset.card_pos.mpr ⟨r, hr⟩
  omega

lemma dg_clq_self {O : Finset V} (hq : Clq G O) {r : V} (hr : r ∈ O) : dg G r O = O.card - 1 := by
  rw [← dg_erase_self, dg_eq_card_of_clq, Finset.card_erase_of_mem hr]
  intro w hw
  exact hq r hr w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm

/-- The degree-five step shared by `P3` and `Q19`. -/
lemma pair5 {W : Finset V} {v p q : V} (hv : v ∈ W) (hmin : ∀ x ∈ W, 5 ≤ dg G x W)
    (hp : p ∈ nb G v W) (hq : q ∈ nb G v W) (hpq : p ≠ q) (npq : ¬ G.Adj p q)
    (hd : dg G v W = 5) :
    2 * (dg G p (nn G v W) + dg G q (nn G v W)) + 18
      ≤ P G (nb G v W) + 2 * cr G (nb G v W) (nn G v W) := by
  have hNc : (nb G v W).card = 5 := by rw [card_nb, hd]
  have hOc : (rest2 (nb G v W) p q).card = 3 := by have := card_rest2 hp hq hpq; omega
  have hPN := P_rest2 (G := G) hp hq hpq
  simp only [npq, if_false, mul_zero, add_zero] at hPN
  have hX : cr G (nb G v W) (nn G v W) = dg G p (nn G v W) + dg G q (nn G v W)
      + ∑ o ∈ rest2 (nb G v W) p q, dg G o (nn G v W) := by
    unfold cr; exact sum_rest2 hp hq hpq _
  have hO : ∀ o ∈ rest2 (nb G v W) p q, 4 ≤ dg G o (nb G v W) + dg G o (nn G v W) := by
    intro o ho
    have hoN := rest2_subset _ p q ho
    have := dg_split (G := G) hv hoN
    have := hmin o (nb_subset v W hoN)
    omega
  have hsum : 4 * 3 ≤ ∑ o ∈ rest2 (nb G v W) p q, (dg G o (nb G v W) + dg G o (nn G v W)) := by
    calc 4 * 3 = ∑ _o ∈ rest2 (nb G v W) p q, 4 := by rw [Finset.sum_const, smul_eq_mul, hOc]
      _ ≤ _ := Finset.sum_le_sum hO
  rw [Finset.sum_add_distrib] at hsum
  have hcr := cr_rest2_N (G := G) hp hq hpq
  unfold cr at hcr
  have hPO := P_le (G := G) (rest2 (nb G v W) p q)
  rw [hOc] at hPO
  omega

/-! ### The 18-vertex lemma -/

theorem P3 {W : Finset V} (hA : Adm G W) (hc : W.card = 18) (hα : AlphaLe G W 3)
    (hP : P G W ≤ 110) : HasK6 G W := by
  by_contra hK
  obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
  have hmd := mindeg_le (G := G) hv hmin
  rw [hc] at hmd
  have hUα : AlphaLe G (nn G v W) 2 := alpha_nn hv hα
  have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
  have hUc : (nn G v W).card = 17 - dg G v W := by have := card_split (G := G) hv; omega
  have hPU := P_ge_of_alpha2 hUα hUK
  rw [hUc] at hPU
  have hacc := accounting (G := G) hv hmin
  have hsplit := P_split (G := G) hv
  have hNc : (nb G v W).card = dg G v W := card_nb v W
  have hNq : dg G v W ≥ 5 → ¬ Clq G (nb G v W) :=
    fun h5 hq => hK (k6_of_nb hv subset_rfl (by omega) hq)
  have hd6 : dg G v W ≤ 6 := by omega
  by_cases hd4 : dg G v W ≤ 4
  · generalize dg G v W = d at hacc hPU hd4
    interval_cases d <;> simp at hacc hPU <;> omega
  by_cases hd5 : dg G v W = 5
  · obtain ⟨p, hp, q, hq, hpq, npq⟩ := exists_nonadj_pair (hNq (by omega))
    have h5 := pair5 (G := G) hv (fun x hx => hd5 ▸ hmin x hx) hp hq hpq npq hd5
    have hcov := cover_two (nn_subset v W) (nb_subset v W hp) (nb_subset v W hq)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hp)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hq) hpq npq hα hK
    rw [hUc, hd5] at hcov
    rw [hd5] at hPU hsplit
    omega
  have hd6' : dg G v W = 6 := by omega
  -- the degree-six case
  have hU58 := P_ge_58 (by rw [hUc, hd6']) hUα hUK
  have hcap := local_cap hA hv hd6'
  have hms := mindeg_sum (G := G) hv hmin
  rw [hd6'] at hms
  rw [hd6'] at hsplit
  have hPN : P G (nb G v W) = 20 := by omega
  have hX : cr G (nb G v W) (nn G v W) = 10 := by omega
  -- every neighbour has exactly five neighbours outside `v`
  have hle : ∀ a ∈ nb G v W, 5 ≤ dg G a (nn G v W) + dg G a (nb G v W) := by
    intro a ha
    have := dg_split (G := G) hv ha
    have := hmin a (nb_subset v W ha)
    omega
  have hsum : ∑ a ∈ nb G v W, (dg G a (nn G v W) + dg G a (nb G v W))
      = ∑ _a ∈ nb G v W, 5 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hNc, hd6']
    unfold P cr at hPN hX; omega
  have hex : ∀ a ∈ nb G v W, dg G a (nn G v W) + dg G a (nb G v W) = 5 :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm |> fun h a ha => (h a ha).symm
  -- non-adjacent pairs have small degree sums inside `N`
  have hpair : ∀ p ∈ nb G v W, ∀ q ∈ nb G v W, p ≠ q → ¬ G.Adj p q →
      dg G p (nb G v W) + dg G q (nb G v W) ≤ 4 := by
    intro p hp q hq hpq npq
    have hcov := cover_two (nn_subset v W) (nb_subset v W hp) (nb_subset v W hq)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hp)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hq) hpq npq hα hK
    rw [hUc, hd6'] at hcov
    have := hex p hp; have := hex q hq
    omega
  have hNq' : ¬ Clq G (nb G v W) := hNq (by omega)
  obtain ⟨p, hp, q, hq, hpq, npq⟩ := exists_nonadj_pair hNq'
  have hOc : (rest2 (nb G v W) p q).card = 4 := by have := card_rest2 hp hq hpq; omega
  have hPNr := P_rest2 (G := G) hp hq hpq
  simp only [npq, if_false, mul_zero, add_zero] at hPNr
  have hdp : dg G p (nb G v W) = dg G p (rest2 (nb G v W) p q) := by
    have := dg_rest2 (G := G) (x := p) hp hq hpq; simp [npq] at this; omega
  have hdq : dg G q (nb G v W) = dg G q (rest2 (nb G v W) p q) := by
    have := dg_rest2 (G := G) (x := q) hp hq hpq
    simp [G.adj_comm q p, npq] at this; omega
  have hpq4 := hpair p hp q hq hpq npq
  have hPO := P_le (G := G) (rest2 (nb G v W) p q)
  rw [hOc] at hPO
  have hPO12 : P G (rest2 (nb G v W) p q) = 12 := by omega
  have hOq : Clq G (rest2 (nb G v W) p q) := clq_of_P (by rw [hOc]; omega)
  have hOsub : (rest2 (nb G v W) p q) ⊆ (nb G v W) := rest2_subset (nb G v W) p q
  have hpO := p_not_mem_rest2 (nb G v W) p q
  have hqO := q_not_mem_rest2 (nb G v W) p q
  have hpO4 := dg_le_card (G := G) p (rest2 (nb G v W) p q)
  have hqO4 := dg_le_card (G := G) q (rest2 (nb G v W) p q)
  -- if `p` or `q` sees all of `(rest2 (nb G v W) p q)`, we have a `K6`
  have star : ∀ x ∈ (nb G v W), x ∉ (rest2 (nb G v W) p q) → dg G x (rest2 (nb G v W) p q) = 4 → False := by
    intro x hx hxO h4
    have hq' : Clq G (insert x (rest2 (nb G v W) p q)) :=
      clq_insert hOq (fun y hy _ => all_adj_of_dg (by rw [h4, hOc]) y hy)
    exact hK (k6_of_nb hv (Finset.insert_subset hx hOsub)
      (by rw [Finset.card_insert_of_notMem hxO]; omega) hq')
  have hp3 : dg G p (rest2 (nb G v W) p q) ≤ 3 := by
    by_contra h; exact star p hp hpO (by omega)
  have hq3 : dg G q (rest2 (nb G v W) p q) ≤ 3 := by
    by_contra h; exact star q hq hqO (by omega)
  -- a non-neighbour of `p` (resp. `q`) in `(rest2 (nb G v W) p q)` has three neighbours in `(rest2 (nb G v W) p q)`
  have other : ∀ x ∈ (nb G v W), x ∉ (rest2 (nb G v W) p q) → dg G x (rest2 (nb G v W) p q) ≤ 3 → dg G x (nb G v W) ≤ 1 := by
    intro x hx hxO h3
    obtain ⟨r, hr, nr⟩ := exists_nonadj (G := G) (v := x) (O := rest2 (nb G v W) p q) (by omega)
    have hrN := hOsub hr
    have hxr : x ≠ r := fun h => hxO (h ▸ hr)
    have := hpair x hx r hrN hxr nr
    have hr3 : 3 ≤ dg G r (nb G v W) := by
      have := dg_clq_self hOq hr
      have := dg_mono (G := G) (v := r) hOsub
      omega
    omega
  have := other p hp hpO hp3
  have := other q hq hqO hq3
  omega

end Erdos617

-- ===== Q19.lean =====

/-!
# Erdős Problem 617, r = 6: the 19-vertex clique lemma

`Q19` (Sneiderman, Proposition 4.1): an admissible set of 19 vertices with independence number at
most three and at most 66 edges contains a `K6`.

The degree-six case is organised differently from the paper. If three neighbours of `v` are
pairwise non-adjacent we follow the paper's triangle argument (with a strengthened cover bound).
Otherwise we use two disjoint non-adjacent pairs, which replaces the paper's analysis of
triangle-free graphs on six vertices.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma dg_pos_of_adj {v y : V} {S : Finset V} (hy : y ∈ S) (h : G.Adj v y) : 1 ≤ dg G v S := by
  rw [dg_eq_card]; exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩⟩

lemma sum_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : V → ℕ) :
    ∑ x ∈ ({a, b, c} : Finset V), f x = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]; ring

lemma sum_two {a b : V} (hab : a ≠ b) (f : V → ℕ) :
    ∑ x ∈ ({a, b} : Finset V), f x = f a + f b := by
  rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]

lemma card_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

lemma not_adj_of_dg_zero {v y : V} {S : Finset V} (h : dg G v S = 0) (hy : y ∈ S) :
    ¬ G.Adj v y := fun hadj => by have := dg_pos_of_adj hy hadj; omega

/-- The degree-six case of the 19-vertex lemma. -/
lemma q19_six {W : Finset V} {v : V} (hv : v ∈ W) (hd : dg G v W = 6)
    (hUc : (nn G v W).card = 12) (hmin : ∀ x ∈ W, 6 ≤ dg G x W) (hα : AlphaLe G W 3)
    (hK : ¬ HasK6 G W) (hcap : P G (nb G v W) ≤ 20)
    (hbud : P G (nb G v W) + 2 * cr G (nb G v W) (nn G v W) ≤ 48) : False := by
  -- facts about `N = nb v W` and `U = nn v W`
  have hNc : (nb G v W).card = 6 := by rw [card_nb, hd]
  have hNW : nb G v W ⊆ W := nb_subset v W
  have hUW : nn G v W ⊆ W := nn_subset v W
  have hdisj : Disjoint (nb G v W) (nn G v W) := disjoint_nb_nn v W
  have hx : ∀ a ∈ nb G v W, 5 ≤ dg G a (nn G v W) + dg G a (nb G v W) := by
    intro a ha
    have := dg_split (G := G) hv ha
    have := hmin a (hNW ha)
    omega
  have cov2 : ∀ a ∈ nb G v W, ∀ b ∈ nb G v W, a ≠ b → ¬ G.Adj a b →
      7 ≤ dg G a (nn G v W) + dg G b (nn G v W) := by
    intro a ha b hb hab nab
    have := cover_two hUW (hNW ha) (hNW hb) (Finset.disjoint_left.mp hdisj ha)
      (Finset.disjoint_left.mp hdisj hb) hab nab hα hK
    omega
  have cov2s : ∀ a ∈ nb G v W, ∀ b ∈ nb G v W, ∀ c ∈ nb G v W, a ≠ b → a ≠ c → b ≠ c →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      8 ≤ dg G a (nn G v W) + dg G c (nn G v W) := by
    intro a ha b hb c hc hab hac hbc nab nac nbc
    have := cover_two_strong hUW (hNW ha) (hNW hb) (hNW hc) (Finset.disjoint_left.mp hdisj ha)
      (Finset.disjoint_left.mp hdisj hb) (Finset.disjoint_left.mp hdisj hc) hab hac hbc
      nab nac nbc hα hK
    omega
  have k6 : ∀ S ⊆ nb G v W, 5 ≤ S.card → Clq G S → False :=
    fun S hS hc hq => hK (k6_of_nb hv hS hc hq)
  have α4 : ∀ S ⊆ nb G v W, Indep G S → S.card ≤ 3 :=
    fun S hS hI => hα S (hS.trans hNW) hI
  have hXsum : cr G (nb G v W) (nn G v W) = ∑ a ∈ nb G v W, dg G a (nn G v W) := rfl
  -- generalise
  generalize nb G v W = N at *
  generalize nn G v W = U at *
  -- Case A: three pairwise non-adjacent neighbours
  by_cases hA : ∃ a ∈ N, ∃ b ∈ N, ∃ c ∈ N, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, nab, nac, nbc⟩ := hA
    have hTN : ({a, b, c} : Finset V) ⊆ N := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hTc := card_three hab hac hbc
    have hTind : Indep G ({a, b, c} : Finset V) := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nab | exact nac | exact nbc
        | exact fun h => nab h.symm | exact fun h => nac h.symm | exact fun h => nbc h.symm
    obtain ⟨T, hT⟩ : ∃ T : Finset V, T = {a, b, c} := ⟨_, rfl⟩
    rw [← hT] at hTN hTc hTind
    obtain ⟨R, hR⟩ : ∃ R : Finset V, R = N \ T := ⟨_, rfl⟩
    have hRc : R.card = 3 := by
      have := Finset.card_sdiff_add_card_eq_card hTN; rw [← hR] at this; omega
    have hTR : Disjoint T R := hR ▸ Finset.disjoint_sdiff
    have hNTR : T ∪ R = N := hR ▸ Finset.union_sdiff_of_subset hTN
    have hRN : R ⊆ N := hR ▸ Finset.sdiff_subset
    have hPN : P G N = P G R + 2 * cr G T R := by
      rw [← hNTR, P_union hTR, P_of_indep hTind]; ring
    have hXs : ∑ y ∈ N, dg G y U = (dg G a U + dg G b U + dg G c U) + ∑ y ∈ R, dg G y U := by
      rw [← hNTR, Finset.sum_union hTR, hT, sum_three hab hac hbc]
    have hcrRN : cr G R N = cr G T R + P G R := by
      rw [← hNTR, cr_union_right hTR, cr_symm R T]; rfl
    have hRx : ∀ r ∈ R, 5 ≤ dg G r U + dg G r N := fun r hr => hx r (hRN hr)
    have hRsum : 5 * 3 ≤ ∑ r ∈ R, (dg G r U + dg G r N) := by
      calc 5 * 3 = ∑ _r ∈ R, 5 := by rw [Finset.sum_const, smul_eq_mul, hRc]
        _ ≤ _ := Finset.sum_le_sum hRx
    rw [Finset.sum_add_distrib] at hRsum
    have hcrRN' : ∑ r ∈ R, dg G r N = cr G R N := rfl
    have hPR := P_le (G := G) R
    rw [hRc] at hPR
    have p1 := cov2s a ha b hb c hc hab hac hbc nab nac nbc
    have p2 := cov2s a ha c hc b hb hac hab (Ne.symm hbc) nac nab (fun h => nbc h.symm)
    have p3 := cov2s b hb a ha c hc (Ne.symm hab) hbc hac (fun h => nab h.symm) nbc nac
    have hPR6 : P G R = 6 := by omega
    have hRq : Clq G R := clq_of_P (by rw [hRc]; omega)
    have hxa : dg G a U = 4 := by omega
    have hxb : dg G b U = 4 := by omega
    have hxc : dg G c U = 4 := by omega
    -- equality on `R`
    have hReq : ∀ r ∈ R, dg G r U + dg G r N = 5 := by
      have hle : ∀ r ∈ R, 5 ≤ dg G r U + dg G r N := hRx
      have hs : ∑ r ∈ R, (dg G r U + dg G r N) = ∑ _r ∈ R, 5 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hRc]; omega
      intro r hr
      exact ((Finset.sum_eq_sum_iff_of_le hle).mp hs.symm r hr).symm
    -- a cross non-edge
    have hcrTR : cr G T R = dg G a R + dg G b R + dg G c R := by
      unfold cr; rw [hT, sum_three hab hac hbc]
    have key : ∀ t ∈ T, t ∈ N → dg G t U = 4 → dg G t R < 3 → False := by
      intro t htT htN ht4 ht3
      obtain ⟨r, hr, ntr⟩ := exists_nonadj (G := G) (v := t) (O := R) (by omega)
      have hrN : r ∈ N := hRN hr
      have hrT : r ∉ T := (Finset.mem_sdiff.mp (hR ▸ hr)).2
      have htr : t ≠ r := fun h => hrT (h ▸ htT)
      have hdrN : dg G r N = dg G r T + dg G r R := by rw [← hNTR, dg_union hTR]
      have hdrR : dg G r R = 2 := by rw [dg_clq_self hRq hr, hRc]
      have hdrT : 1 ≤ dg G r T := by
        by_contra h0
        have h0' : dg G r T = 0 := by omega
        have hI : Indep G (insert r T) :=
          indep_insert hTind (fun y hy => not_adj_of_dg_zero h0' hy)
        have := α4 _ (Finset.insert_subset hrN hTN) hI
        rw [Finset.card_insert_of_notMem hrT] at this
        omega
      have := cov2 t htN r hrN htr ntr
      have := hReq r hr
      omega
    have hmem : ∀ y, y ∈ ({a, b, c} : Finset V) ↔ y = a ∨ y = b ∨ y = c := by
      intro y; simp
    by_cases h1 : dg G a R < 3
    · exact key a (by rw [hT]; simp) ha hxa h1
    by_cases h2 : dg G b R < 3
    · exact key b (by rw [hT]; simp) hb hxb h2
    by_cases h3 : dg G c R < 3
    · exact key c (by rw [hT]; simp) hc hxc h3
    omega
  -- Case B: no three pairwise non-adjacent neighbours
  have hα2 : AlphaLe G N 2 := by
    intro S hS hI
    by_contra h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Finset.two_lt_card (s := S)).mp (by omega)
    exact hA ⟨a, hS ha, b, hS hb, c, hS hc, hab, hac, hbc, hI a ha b hb hab, hI a ha c hc hac,
      hI b hb c hc hbc⟩
  -- two disjoint non-adjacent pairs are impossible
  have B1 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ∀ d ∈ N, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → ¬ G.Adj a b → ¬ G.Adj c d → False := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd nab ncd
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset V, Q = {a, b, c, d} := ⟨_, rfl⟩
    have hQN : Q ⊆ N := by
      intro y hy; simp only [hQ, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hQc : Q.card = 4 := by
      rw [hQ, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    obtain ⟨R, hR⟩ : ∃ R : Finset V, R = N \ Q := ⟨_, rfl⟩
    have hRc : R.card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hQN; rw [← hR] at this; omega
    have hQR : Disjoint Q R := hR ▸ Finset.disjoint_sdiff
    have hNQR : Q ∪ R = N := hR ▸ Finset.union_sdiff_of_subset hQN
    have hRN : R ⊆ N := hR ▸ Finset.sdiff_subset
    obtain ⟨e, f, hef, hRef⟩ := Finset.card_eq_two.mp hRc
    have heR : e ∈ R := by rw [hRef]; simp
    have hfR : f ∈ R := by rw [hRef]; simp
    have heN : e ∈ N := hRN heR
    have hfN : f ∈ N := hRN hfR
    have hsQ : ∀ g : V → ℕ, ∑ y ∈ Q, g y = g a + g b + g c + g d := by
      intro g
      rw [hQ, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]; ring
    have hsR : ∀ g : V → ℕ, ∑ y ∈ R, g y = g e + g f := by
      intro g; rw [hRef, sum_two hef]
    have hsN : ∀ g : V → ℕ, ∑ y ∈ N, g y = (g a + g b + g c + g d) + (g e + g f) := by
      intro g; rw [← hNQR, Finset.sum_union hQR, hsQ, hsR]
    have hX := hsN (fun y => dg G y U)
    have q1 := cov2 a ha b hb hab nab
    have q2 := cov2 c hc d hd hcd ncd
    -- degree domination inside `N`
    have dom : ∀ y ∈ N, ∀ z ∈ N, y ≠ z → ¬ G.Adj y z → 4 ≤ dg G y N + dg G z N := by
      intro y hy z hz hyz nyz
      have := cover_two_alpha2 (rest2_subset N y z) hy hz (p_not_mem_rest2 N y z)
        (q_not_mem_rest2 N y z) hyz nyz hα2
      have := card_rest2 hy hz hyz
      have := dg_mono (G := G) (v := y) (rest2_subset N y z)
      have := dg_mono (G := G) (v := z) (rest2_subset N y z)
      omega
    by_cases hadj : G.Adj e f
    · -- `P N = P Q + 2 + 2 cr Q R`
      have hPR : P G R = 2 := by
        rw [hRef, Finset.insert_eq, P_union (Finset.disjoint_singleton.mpr hef), P_singleton,
          P_singleton, cr_singleton_left, dg_singleton]; simp [hadj]
      have hPN : P G N = P G Q + P G R + 2 * cr G Q R := by rw [← hNQR, P_union hQR]
      have hcrRN : cr G R N = cr G Q R + P G R := by
        rw [← hNQR, cr_union_right hQR, cr_symm R Q]; rfl
      have hRx : 10 ≤ (dg G e U + dg G e N) + (dg G f U + dg G f N) := by
        have := hx e heN; have := hx f hfN; omega
      have hcrRN' : cr G R N = dg G e N + dg G f N := by unfold cr; rw [hsR]
      -- `P Q ≥ 4`
      have hab_cd : 2 ≤ dg G a {c, d} + dg G b {c, d} := by
        have := cover_two_alpha2 (A := {c, d}) (S := N)
          (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)) ha hb
          (by simp [hac, had]) (by simp [hbc, hbd]) hab nab hα2
        rwa [Finset.card_pair hcd] at this
      have hPQ : 4 ≤ P G Q := by
        have hdisj2 : Disjoint ({a, b} : Finset V) {c, d} := by
          simp [hac, had, hbc, hbd, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd]
        have hQ2 : Q = ({a, b} : Finset V) ∪ {c, d} := by
          rw [hQ]; ext y
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
        rw [hQ2, P_union hdisj2]
        have : cr G ({a, b} : Finset V) {c, d} = dg G a {c, d} + dg G b {c, d} := by
          unfold cr; rw [sum_two hab]
        omega
      omega
    · -- `e`, `f` non-adjacent: three disjoint non-adjacent pairs
      have q3 := cov2 e heN f hfN hef hadj
      have hPN := hsN (fun y => dg G y N)
      have d1 := dom a ha b hb hab nab
      have d2 := dom c hc d hd hcd ncd
      have d3 := dom e heN f hfN hef hadj
      have : P G N = ∑ y ∈ N, dg G y N := rfl
      omega
  -- a non-adjacent pair
  have hNq : ¬ Clq G N := by
    intro hq; have := P_of_clq hq; rw [hNc] at this; omega
  obtain ⟨p, hp, q, hq, hpq, npq⟩ := exists_nonadj_pair hNq
  have hOc : (rest2 N p q).card = 4 := by have := card_rest2 hp hq hpq; omega
  have hON := rest2_subset N p q
  have hpO := p_not_mem_rest2 N p q
  have hqO := q_not_mem_rest2 N p q
  by_cases hOq : Clq G (rest2 N p q)
  · by_cases hp4 : dg G p (rest2 N p q) = 4
    · exact k6 (insert p (rest2 N p q)) (Finset.insert_subset hp hON)
        (by rw [Finset.card_insert_of_notMem hpO]; omega)
        (clq_insert hOq (fun y hy _ => all_adj_of_dg (by rw [hp4, hOc]) y hy))
    by_cases hq4 : dg G q (rest2 N p q) = 4
    · exact k6 (insert q (rest2 N p q)) (Finset.insert_subset hq hON)
        (by rw [Finset.card_insert_of_notMem hqO]; omega)
        (clq_insert hOq (fun y hy _ => all_adj_of_dg (by rw [hq4, hOc]) y hy))
    have hp3 := dg_le_card (G := G) p (rest2 N p q)
    have hq3 := dg_le_card (G := G) q (rest2 N p q)
    obtain ⟨r, hr, npr⟩ := exists_nonadj (G := G) (v := p) (O := rest2 N p q) (by omega)
    obtain ⟨s, hs, nqs⟩ := exists_nonadj (G := G) (v := q) (O := rest2 N p q) (by omega)
    have hpr : p ≠ r := fun h => hpO (h ▸ hr)
    have hqs : q ≠ s := fun h => hqO (h ▸ hs)
    have hps : p ≠ s := fun h => hpO (h ▸ hs)
    have hqr : q ≠ r := fun h => hqO (h ▸ hr)
    have hrs : r ≠ s := by
      rintro rfl
      exact hA ⟨p, hp, q, hq, r, hON hr, hpq, hpr, hqr, npq, npr, nqs⟩
    exact B1 p hp r (hON hr) q hq s (hON hs) hpr hpq hps (Ne.symm hqr) hrs hqs npr nqs
  · obtain ⟨c, hc, d, hd, hcd, ncd⟩ := exists_nonadj_pair hOq
    have hpc : p ≠ c := fun h => hpO (h ▸ hc)
    have hpd : p ≠ d := fun h => hpO (h ▸ hd)
    have hqc : q ≠ c := fun h => hqO (h ▸ hc)
    have hqd : q ≠ d := fun h => hqO (h ▸ hd)
    exact B1 p hp q hq c (hON hc) d (hON hd) hpq hpc hpd hqc hqd hcd npq ncd

/-- Sneiderman's Proposition 4.1. -/
theorem Q19 {W : Finset V} (hA : Adm G W) (hc : W.card = 19) (hα : AlphaLe G W 3)
    (hP : P G W ≤ 132) : HasK6 G W := by
  by_contra hK
  obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
  have hmd := mindeg_le (G := G) hv hmin
  rw [hc] at hmd
  have hUα : AlphaLe G (nn G v W) 2 := alpha_nn hv hα
  have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
  have hUc : (nn G v W).card = 18 - dg G v W := by have := card_split (G := G) hv; omega
  have hPU := P_ge_of_alpha2 hUα hUK
  rw [hUc] at hPU
  have hacc := accounting (G := G) hv hmin
  have hsplit := P_split (G := G) hv
  have hNq : dg G v W ≥ 5 → ¬ Clq G (nb G v W) :=
    fun h5 hq => hK (k6_of_nb hv subset_rfl (by rw [card_nb]; omega) hq)
  have hd6 : dg G v W ≤ 6 := by omega
  by_cases hd3 : dg G v W ≤ 3
  · generalize dg G v W = d at hacc hPU hd3
    interval_cases d <;> simp at hacc hPU <;> omega
  by_cases hd4 : dg G v W = 4
  · rw [hd4] at hUc hPU hacc
    simp at hPU hacc
    have hUne : (nn G v W).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hUne
    have h8 := dg_ge_of_alpha2 hx hUα hUK
    rw [hUc] at h8
    have hrest : ∀ y ∈ (nn G v W).erase x, 8 ≤ dg G y (nn G v W) := by
      intro y hy
      have := dg_ge_of_alpha2 (Finset.mem_of_mem_erase hy) hUα hUK
      omega
    have hsum := Finset.add_sum_erase (nn G v W) (fun y => dg G y (nn G v W)) hx
    have hsum2 : 8 * 13 ≤ ∑ y ∈ (nn G v W).erase x, dg G y (nn G v W) := by
      calc 8 * 13 = ∑ _y ∈ (nn G v W).erase x, 8 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx, hUc]
        _ ≤ _ := Finset.sum_le_sum hrest
    have hPUeq : P G (nn G v W) = ∑ y ∈ nn G v W, dg G y (nn G v W) := rfl
    have hx8 : dg G x (nn G v W) = 8 := by omega
    have hx5 : (nn G x (nn G v W)).card = 5 := by
      have := card_split (G := G) hx; omega
    exact terminal (hA.mono (nn_subset v W)) hUα hUK hx hx5 (by omega)
  by_cases hd5 : dg G v W = 5
  · obtain ⟨p, hp, q, hq, hpq, npq⟩ := exists_nonadj_pair (hNq (by omega))
    have h5 := pair5 (G := G) hv (fun x hx => hd5 ▸ hmin x hx) hp hq hpq npq hd5
    have hcov := cover_two (nn_subset v W) (nb_subset v W hp) (nb_subset v W hq)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hp)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hq) hpq npq hα hK
    rw [hUc, hd5] at hcov
    rw [hd5] at hPU hsplit
    omega
  have hd6' : dg G v W = 6 := by omega
  rw [hd6'] at hUc hPU hsplit
  exact q19_six hv hd6' hUc (fun x hx => hd6' ▸ hmin x hx) hα hK (local_cap hA hv hd6')
    (by omega)

end Erdos617

-- ===== Big.lean =====

/-!
# Erdős Problem 617, r = 6: the 25-, 24- and 31-vertex lemmas

* `H25` (Sneiderman, Proposition 5.1): admissible, 25 vertices, `α ≤ 4`, at most 81 edges ⟹ `K6`.
* `P4`  (Sneiderman, Proposition 5.2): admissible, 24 vertices, `α ≤ 4`, at most 70 edges ⟹ `K6`.
* `T31` (Sneiderman, Proposition 6.1): admissible, 31 vertices, `α ≤ 5` ⟹ at least 97 edges.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Averaging inside the non-neighbourhood of a minimum-degree vertex, then applying a lemma on
`q` vertices. -/
lemma avg_apply {U : Finset V} (q : ℕ) (hq : q ≤ U.card) (bound : ℕ)
    (havg : P G U * (q * (q - 1)) < (bound + 1) * (U.card * (U.card - 1)))
    (L : ∀ S ⊆ U, S.card = q → P G S ≤ bound → HasK6 G S) : HasK6 G U := by
  obtain ⟨S, hSU, hSc, hS⟩ := exists_subset_avg (G := G) U q hq
  refine (L S hSU hSc ?_).mono hSU
  by_contra h
  push Not at h
  have : (bound + 1) * (U.card * (U.card - 1)) ≤ P G S * (U.card * (U.card - 1)) :=
    Nat.mul_le_mul_right _ h
  omega

theorem H25 {W : Finset V} (hA : Adm G W) (hc : W.card = 25) (hα : AlphaLe G W 4)
    (hP : P G W ≤ 162) : HasK6 G W := by
  by_contra hK
  obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
  have hmd := mindeg_le (G := G) hv hmin
  rw [hc] at hmd
  have hUα : AlphaLe G (nn G v W) 3 := alpha_nn hv hα
  have hUA : Adm G (nn G v W) := hA.mono (nn_subset v W)
  have hUc : (nn G v W).card = 24 - dg G v W := by have := card_split (G := G) hv; omega
  have hacc := accounting (G := G) hv hmin
  have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
  have L19 : ∀ S ⊆ nn G v W, S.card = 19 → P G S ≤ 132 → HasK6 G S :=
    fun S hS hSc hSP => Q19 (hUA.mono hS) hSc (hUα.mono hS) hSP
  have hd6 : dg G v W ≤ 6 := by omega
  by_cases hd5 : dg G v W ≤ 5
  · apply hUK
    refine avg_apply 19 (by omega) 132 ?_ L19
    rw [hUc]
    generalize dg G v W = d at hacc hd5
    interval_cases d <;> simp at hacc ⊢ <;> omega
  have hd6' : dg G v W = 6 := by omega
  have hcap := local_cap hA hv hd6'
  have hms := mindeg_sum (G := G) hv hmin
  have hsplit := P_split (G := G) hv
  rw [hd6'] at hms hsplit hUc
  exact hUK (P3 hUA hUc hUα (by omega))

theorem P4 {W : Finset V} (hA : Adm G W) (hc : W.card = 24) (hα : AlphaLe G W 4)
    (hP : P G W ≤ 140) : HasK6 G W := by
  by_contra hK
  obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
  have hmd := mindeg_le (G := G) hv hmin
  rw [hc] at hmd
  have hUα : AlphaLe G (nn G v W) 3 := alpha_nn hv hα
  have hUA : Adm G (nn G v W) := hA.mono (nn_subset v W)
  have hUc : (nn G v W).card = 23 - dg G v W := by have := card_split (G := G) hv; omega
  have hacc := accounting (G := G) hv hmin
  have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
  have L19 : ∀ S ⊆ nn G v W, S.card = 19 → P G S ≤ 132 → HasK6 G S :=
    fun S hS hSc hSP => Q19 (hUA.mono hS) hSc (hUα.mono hS) hSP
  have hd5 : dg G v W ≤ 5 := by omega
  by_cases hd4 : dg G v W ≤ 4
  · apply hUK
    refine avg_apply 19 (by omega) 132 ?_ L19
    rw [hUc]
    generalize dg G v W = d at hacc hd4
    interval_cases d <;> simp at hacc ⊢ <;> omega
  have hd5' : dg G v W = 5 := by omega
  -- `N[v]` is not a `K6`, so `N` spans at most nine edges
  have hPN : P G (nb G v W) ≤ 18 := by
    by_contra h
    have hle := P_le (G := G) (nb G v W)
    rw [card_nb, hd5'] at hle
    have hq : Clq G (nb G v W) := clq_of_P (by rw [card_nb, hd5']; have := P_even (G := G) (nb G v W); rcases this with ⟨k, hk⟩; omega)
    exact hK (k6_of_nb hv subset_rfl (by rw [card_nb]; omega) hq)
  have hms := mindeg_sum (G := G) hv hmin
  have hsplit := P_split (G := G) hv
  rw [hd5'] at hms hsplit hUc
  exact hUK (P3 hUA hUc hUα (by omega))

/-- Removing a `K6` from an admissible set. -/
lemma peel {W : Finset V} {s : ℕ} (hA : Adm G W) (hα : AlphaLe G W (s + 1)) (hs : s ≤ 4)
    (hK : HasK6 G W) :
    ∃ W' ⊆ W, W'.card + 6 = W.card ∧ AlphaLe G W' s ∧ P G W' + 30 ≤ P G W := by
  obtain ⟨B, hBW, hBc, hBq⟩ := hK
  exact ⟨W \ B, Finset.sdiff_subset, peel_card hBW hBc, peel_alpha hA hα hs hBW hBc hBq,
    peel_P hBW hBc hBq⟩

/-- In an admissible set with independence number two, a `K6` forces the rest to be a clique. -/
lemma no_k6_thirteen {C : Finset V} (hA : Adm G C) (hc : C.card = 13) (hα : AlphaLe G C 2) :
    ¬ HasK6 G C := by
  rintro ⟨B, hBC, hBc, hBq⟩
  have hDc : (C \ B).card = 7 := by have := peel_card hBC hBc; omega
  by_cases hDq : Clq G (C \ B)
  · have := hA _ Finset.sdiff_subset hDc
    rw [P_of_clq hDq, hDc] at this
    omega
  · obtain ⟨x, hx, y, hy, hxy, nxy⟩ := exists_nonadj_pair hDq
    have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
    have hyB : y ∉ B := (Finset.mem_sdiff.mp hy).2
    have h1 := hA.dg_clq6_le_one hBC hBc hBq (Finset.sdiff_subset hx) hxB
    have h2 := hA.dg_clq6_le_one hBC hBc hBq (Finset.sdiff_subset hy) hyB
    have hcov := cover_two_alpha2 hBC (Finset.sdiff_subset hx) (Finset.sdiff_subset hy) hxB hyB
      hxy nxy hα
    omega

theorem T31 {W : Finset V} (hA : Adm G W) (hc : W.card = 31) (hα : AlphaLe G W 5) :
    194 ≤ P G W := by
  by_contra hlt
  have hP : P G W ≤ 192 := by
    obtain ⟨k, hk⟩ := P_even (G := G) W; omega
  -- a first `K6`
  have hK1 : HasK6 G W := by
    by_contra hK
    obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
    have hmd := mindeg_le (G := G) hv hmin
    rw [hc] at hmd
    have hUα : AlphaLe G (nn G v W) 4 := alpha_nn hv hα
    have hUA : Adm G (nn G v W) := hA.mono (nn_subset v W)
    have hUc : (nn G v W).card = 30 - dg G v W := by have := card_split (G := G) hv; omega
    have hacc := accounting (G := G) hv hmin
    have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
    have L25 : ∀ S ⊆ nn G v W, S.card = 25 → P G S ≤ 162 → HasK6 G S :=
      fun S hS hSc hSP => H25 (hUA.mono hS) hSc (hUα.mono hS) hSP
    have hd6 : dg G v W ≤ 6 := by omega
    by_cases hd5 : dg G v W ≤ 5
    · apply hUK
      refine avg_apply 25 (by omega) 162 ?_ L25
      rw [hUc]
      generalize dg G v W = d at hacc hd5
      interval_cases d <;> simp at hacc ⊢ <;> omega
    have hd6' : dg G v W = 6 := by omega
    have hcap := local_cap hA hv hd6'
    have hms := mindeg_sum (G := G) hv hmin
    have hsplit := P_split (G := G) hv
    rw [hd6'] at hms hsplit hUc
    exact hUK (P4 hUA hUc hUα (by omega))
  -- peel three cliques
  obtain ⟨W1, hW1, hW1c, hW1α, hW1P⟩ := peel hA (s := 4) hα (by omega) hK1
  have hA1 : Adm G W1 := hA.mono hW1
  have hK2 := H25 hA1 (by omega) hW1α (by omega)
  obtain ⟨W2, hW2, hW2c, hW2α, hW2P⟩ := peel hA1 (s := 3) hW1α (by omega) hK2
  have hA2 : Adm G W2 := hA1.mono hW2
  have hK3 := Q19 hA2 (by omega) hW2α (by omega)
  obtain ⟨C, hC, hCc, hCα, hCP⟩ := peel hA2 (s := 2) hW2α (by omega) hK3
  have hAC : Adm G C := hA2.mono hC
  have hCc' : C.card = 13 := by omega
  have hCK := no_k6_thirteen hAC hCc' hCα
  -- every vertex of `C` has at least seven neighbours, and some has exactly seven
  have hdeg : ∀ x ∈ C, 7 ≤ dg G x C := by
    intro x hx; have := dg_ge_of_alpha2 hx hCα hCK; omega
  by_cases hex : ∃ x ∈ C, dg G x C = 7
  · obtain ⟨x, hx, hx7⟩ := hex
    have hx5 : (nn G x C).card = 5 := by have := card_split (G := G) hx; omega
    exact terminal hAC hCα hCK hx hx5 (by omega)
  · push Not at hex
    have : 8 * 13 ≤ P G C := by
      rw [P_eq_sum]
      calc 8 * 13 = ∑ _x ∈ C, 8 := by rw [Finset.sum_const, smul_eq_mul, hCc']
        _ ≤ _ := Finset.sum_le_sum (fun x hx => by have := hdeg x hx; have := hex x hx; omega)
    omega

end Erdos617

-- ===== Main.lean =====

/-!
# Erdős Problem 617, r = 6

Every 6-colouring of the edges of `K₃₇` has seven vertices whose induced `K₇` misses a colour
(Sneiderman, Theorem 1.1).

The proof uses one classical input, the special case of **Brooks's theorem** that a graph on 37
vertices with maximum degree at most six and no `K₇` has an independent set of size seven
(Brooks: such a graph is 6-colourable, and some colour class has at least ⌈37/6⌉ = 7 vertices).
It is stated as `BrooksSix` and proved as `brooksSix` from the Brooks proof vendored in
`Erdos617.Brooks`, so `statement_six` is unconditional.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

/-- Brooks's theorem, the case needed here: a `K₇`-free graph on 37 vertices with maximum degree at
most six has an independent set of size seven. -/
def BrooksSix : Prop :=
  ∀ (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj], G.CliqueFree 7 → (∀ v, G.degree v ≤ 6) →
    ∃ s : Finset (Fin 37), s.card = 7 ∧ G.IsIndepSet (s : Set (Fin 37))

/-- The statement of Erdős Problem 617 for `r` colours. -/
def Statement (r : ℕ) : Prop :=
  ∀ χ : Sym2 (Fin (r ^ 2 + 1)) → Fin r, ∃ S : Finset (Fin (r ^ 2 + 1)), S.card = r + 1 ∧
    ∃ c : Fin r, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c

/-- The graph of colour `c`. -/
def colourGraph {n k : ℕ} (χ : Sym2 (Fin n) → Fin k) (c : Fin k) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ χ s(x, y) = c
  symm := ⟨fun x y (h : x ≠ y ∧ χ s(x, y) = c) =>
    (⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩ : y ≠ x ∧ χ s(y, x) = c)⟩
  loopless := ⟨fun x (h : x ≠ x ∧ χ s(x, x) = c) => h.1 rfl⟩

lemma colourGraph_adj {n k : ℕ} (χ : Sym2 (Fin n) → Fin k) (c : Fin k) (x y : Fin n) :
    (colourGraph χ c).Adj x y ↔ x ≠ y ∧ χ s(x, y) = c := Iff.rfl

instance {n k : ℕ} (χ : Sym2 (Fin n) → Fin k) (c : Fin k) :
    DecidableRel (colourGraph χ c).Adj :=
  fun x y => decidable_of_iff _ (colourGraph_adj χ c x y).symm

section colouring

variable {n k : ℕ} (χ : Sym2 (Fin n) → Fin k)

/-- The colour degrees of `x` into `W` add up to the number of other vertices of `W`. -/
lemma sum_dg_colours (x : Fin n) (W : Finset (Fin n)) :
    ∑ c : Fin k, dg (colourGraph χ c) x W = (W.erase x).card := by
  unfold dg
  rw [Finset.sum_comm]
  have h : ∀ y ∈ W, (∑ c : Fin k, if (colourGraph χ c).Adj x y then 1 else 0)
      = if x ≠ y then 1 else 0 := by
    intro y _
    by_cases hxy : x = y
    · simp [colourGraph_adj, hxy]
    · simp [colourGraph_adj, hxy]
  rw [Finset.sum_congr rfl h, ← Finset.card_filter, Finset.filter_ne]

lemma sum_P_colours (W : Finset (Fin n)) :
    ∑ c : Fin k, P (colourGraph χ c) W = W.card * (W.card - 1) := by
  unfold P cr
  rw [Finset.sum_comm]
  calc ∑ x ∈ W, ∑ c : Fin k, dg (colourGraph χ c) x W = ∑ _x ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [sum_dg_colours, Finset.card_erase_of_mem hx]
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

end colouring

/-- The least colour class: admissible, independence number at most six, at most 111 edges.
Such a graph on 37 vertices does not exist (given Brooks's theorem). -/
lemma least_colour (hB : BrooksSix) (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj]
    (hA : Adm G univ) (hαG : AlphaLe G univ 6) (hc : P G univ ≤ 222) : False := by
  obtain ⟨v, -, hmin⟩ := exists_mindeg (G := G) (W := univ) Finset.univ_nonempty
  have hmin' : ∀ x ∈ (univ : Finset (Fin 37)), dg G v univ ≤ dg G x univ := hmin
  by_cases hd5 : dg G v univ ≤ 5
  · -- the non-neighbourhood of `v` contradicts the 31-vertex bound
    have hv := Finset.mem_univ v
    have hUα : AlphaLe G (nn G v univ) 5 := alpha_nn hv hαG
    have hUA : Adm G (nn G v univ) := hA.mono (nn_subset v univ)
    have hUc : (nn G v univ).card = 36 - dg G v univ := by
      have := card_split (G := G) hv; rw [Finset.card_univ, Fintype.card_fin] at this; omega
    have hacc := accounting (G := G) hv hmin'
    obtain ⟨S, hSU, hSc, hS⟩ := exists_subset_avg (G := G) (nn G v univ) 31 (by omega)
    have hT := T31 (hUA.mono hSU) hSc (hUα.mono hSU)
    rw [hUc] at hS
    generalize dg G v univ = d at hacc hd5 hS
    interval_cases d <;> simp at hacc hS <;> omega
  · -- otherwise the colour graph is 6-regular, and Brooks's theorem applies
    have hdeg : ∀ x, dg G x univ ≤ 6 := by
      intro x
      have hsum := Finset.add_sum_erase (univ : Finset (Fin 37)) (fun y => dg G y univ)
        (Finset.mem_univ x)
      have hrest : 6 * 36 ≤ ∑ y ∈ (univ : Finset (Fin 37)).erase x, dg G y univ := by
        calc 6 * 36 = ∑ _y ∈ (univ : Finset (Fin 37)).erase x, 6 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
          _ ≤ _ := Finset.sum_le_sum (fun y _ => by have := hmin y (Finset.mem_univ y); omega)
      have : P G univ = ∑ y ∈ (univ : Finset (Fin 37)), dg G y univ := rfl
      omega
    have hfree : G.CliqueFree 7 := by
      intro s hs
      rw [SimpleGraph.isNClique_iff] at hs
      have hq : Clq G s := fun x hx y hy hxy => hs.1 hx hy hxy
      have := hA s (Finset.subset_univ _) hs.2
      rw [P_of_clq hq, hs.2] at this
      omega
    have hdegG : ∀ x, G.degree x ≤ 6 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
        ← dg_eq_card]
      exact hdeg x
    obtain ⟨s, hsc, hsI⟩ := hB G hfree hdegG
    have hI : Indep G s := fun x hx y hy hxy => hsI hx hy hxy
    have := hαG s (Finset.subset_univ _) hI
    omega


/-- **Erdős Problem 617 for six colours**, assuming the needed case of Brooks's theorem. -/
theorem erdos617_six_of_brooks (hB : BrooksSix) (χ : Sym2 (Fin 37) → Fin 6) :
    ∃ S : Finset (Fin 37), S.card = 7 ∧ ∃ c : Fin 6, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c := by
  by_contra hno
  push Not at hno
  -- independence number at most six in every colour
  have hα : ∀ c, AlphaLe (colourGraph χ c) univ 6 := by
    intro c S _ hI
    by_contra h
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := 7) (by omega)
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno T hTc c
    exact hI x (hTS hx) y (hTS hy) hxy ((colourGraph_adj χ c x y).mpr ⟨hxy, hc⟩)
  -- every colour class is admissible
  have hAdm : ∀ c, Adm (colourGraph χ c) univ := by
    intro c S _ hSc
    have hsum := sum_P_colours χ S
    rw [hSc] at hsum
    have hge : ∀ c' ∈ (univ : Finset (Fin 6)).erase c, 2 ≤ P (colourGraph χ c') S := by
      intro c' _
      obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno S hSc c'
      have hpair : ({x, y} : Finset (Fin 37)) ⊆ S := Finset.insert_subset hx
        (Finset.singleton_subset_iff.mpr hy)
      have h1 := Finset.sum_le_sum_of_subset (f := fun z => dg (colourGraph χ c') z S) hpair
      rw [Finset.sum_insert (by simpa using hxy), Finset.sum_singleton] at h1
      have hadj : (colourGraph χ c').Adj x y := (colourGraph_adj χ c' x y).mpr ⟨hxy, hc⟩
      have h2 := dg_pos_of_adj (G := colourGraph χ c') hy hadj
      have h3 := dg_pos_of_adj (G := colourGraph χ c') hx hadj.symm
      rw [P_eq_sum]; omega
    have h4 : 2 * 5 ≤ ∑ c' ∈ (univ : Finset (Fin 6)).erase c, P (colourGraph χ c') S := by
      calc 2 * 5 = ∑ _c' ∈ (univ : Finset (Fin 6)).erase c, 2 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
        _ ≤ _ := Finset.sum_le_sum hge
    have h5 := Finset.add_sum_erase (univ : Finset (Fin 6))
      (fun c' => P (colourGraph χ c') S) (Finset.mem_univ c)
    omega
  -- a least colour
  obtain ⟨c, hc⟩ : ∃ c, P (colourGraph χ c) univ ≤ 222 := by
    by_contra h
    push Not at h
    have hsum := sum_P_colours (k := 6) χ (univ : Finset (Fin 37))
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have : ∑ _c : Fin 6, 223 ≤ ∑ c : Fin 6, P (colourGraph χ c) univ :=
      Finset.sum_le_sum (fun c _ => h c)
    simp at this; omega
  exact least_colour hB (colourGraph χ c) (hAdm c) (hα c) hc

/-- Erdős Problem 617 holds for `r = 6`, given the case of Brooks's theorem stated above. -/
theorem statement_six_of_brooks (hB : BrooksSix) : Statement 6 := erdos617_six_of_brooks hB

/-- The needed case of Brooks's theorem, from the vendored proof in `Erdos617.Brooks`. -/
theorem brooksSix : BrooksSix := by
  intro G _ hfree hdeg
  have hcol : G.Colorable 6 :=
    SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree (by norm_num) hdeg hfree
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_of_colorable (n := 7) hcol (by simp)
  exact ⟨s, hs.card_eq, hs.isIndepSet⟩

/-- **Erdős Problem 617 for six colours**: every 6-colouring of the edges of `K₃₇` has seven
vertices whose `K₇` misses a colour. -/
theorem erdos617_six (χ : Sym2 (Fin 37) → Fin 6) :
    ∃ S : Finset (Fin 37), S.card = 7 ∧ ∃ c : Fin 6, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c :=
  erdos617_six_of_brooks brooksSix χ

/-- Erdős Problem 617 holds for `r = 6`. -/
theorem statement_six : Statement 6 := statement_six_of_brooks brooksSix

end Erdos617

-- ===== R8/Defs.lean =====

/-!
# Erdős Problem 617, r = 8: basic definitions

Nine-set caps, eight-cliques, complements and the minimum-degree accounting used by the
recursive edge floors. Edge counts are doubled, as in the r = 6 development.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Every nine vertices of `W` span at most 29 edges. -/
def Cap9 (W : Finset V) : Prop := ∀ S ⊆ W, S.card = 9 → P G S ≤ 58

variable (G) in
/-- `W` contains a clique on eight vertices. -/
def HasK8 (W : Finset V) : Prop := ∃ B ⊆ W, B.card = 8 ∧ Clq G B

lemma Cap9.mono {W W' : Finset V} (h : Cap9 G W) (hW : W' ⊆ W) : Cap9 G W' :=
  fun S hS hc => h S (hS.trans hW) hc

lemma HasK8.mono {W W' : Finset V} (h : HasK8 G W') (hW : W' ⊆ W) : HasK8 G W := by
  obtain ⟨B, hB, hc, hq⟩ := h; exact ⟨B, hB.trans hW, hc, hq⟩

/-! ### Complements -/

lemma dg_add_dg_compl {v : V} {W : Finset V} (hv : v ∈ W) :
    dg G v W + dg Gᶜ v W + 1 = W.card := by
  unfold dg
  rw [← Finset.sum_add_distrib]
  have : ∀ w ∈ W, ((if G.Adj v w then 1 else 0) + (if Gᶜ.Adj v w then 1 else 0) : ℕ)
      = if v ≠ w then 1 else 0 := by
    intro w _
    by_cases hvw : v = w
    · subst hvw; simp
    · by_cases h : G.Adj v w <;> simp [SimpleGraph.compl_adj, hvw, h]
  rw [Finset.sum_congr rfl this, ← Finset.card_filter, Finset.filter_ne,
    Finset.card_erase_of_mem hv]
  have := Finset.card_pos.mpr ⟨v, hv⟩
  omega

lemma P_add_P_compl (W : Finset V) : P G W + P Gᶜ W = W.card * (W.card - 1) := by
  unfold P cr
  rw [← Finset.sum_add_distrib]
  calc ∑ x ∈ W, (dg G x W + dg Gᶜ x W) = ∑ _x ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have := dg_add_dg_compl (G := G) hx; omega
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma indep_compl_iff {S : Finset V} : Indep Gᶜ S ↔ Clq G S := by
  constructor
  · intro h x hx y hy hxy
    by_contra hn
    exact h x hx y hy hxy ((SimpleGraph.compl_adj G x y).mpr ⟨hxy, hn⟩)
  · intro h x hx y hy hxy hadj
    exact ((SimpleGraph.compl_adj G x y).mp hadj).2 (h x hx y hy hxy)

lemma clq_compl_iff {S : Finset V} : Clq Gᶜ S ↔ Indep G S := by
  constructor
  · intro h x hx y hy hxy hadj
    exact ((SimpleGraph.compl_adj G x y).mp (h x hx y hy hxy)).2 hadj
  · intro h x hx y hy hxy
    exact (SimpleGraph.compl_adj G x y).mpr ⟨hxy, h x hx y hy hxy⟩

/-! ### Eight-cliques under a nine-set cap -/

/-- A vertex outside an eight-clique has at most one neighbour in it. -/
lemma Cap9.dg_clq8_le_one {W B : Finset V} (hA : Cap9 G W) (hBW : B ⊆ W) (hB : B.card = 8)
    (hq : Clq G B) {x : V} (hx : x ∈ W) (hxB : x ∉ B) : dg G x B ≤ 1 := by
  have h9 : (insert x B).card = 9 := by rw [Finset.card_insert_of_notMem hxB, hB]
  have := hA _ (Finset.insert_subset hx hBW) h9
  rw [P_insert hxB, P_of_clq hq, hB] at this
  omega

/-- A nine-vertex clique violates the cap. -/
lemma Cap9.not_clq9 {W S : Finset V} (hA : Cap9 G W) (hS : S ⊆ W) (hc : 9 ≤ S.card) :
    ¬ Clq G S := by
  intro hq
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := 9) hc
  have := hA T (hTS.trans hS) hTc
  rw [P_of_clq (hq.mono hTS), hTc] at this
  omega

/-- Removing an eight-clique lowers the independence number. -/
lemma peel8_alpha {W B : Finset V} {s : ℕ} (hA : Cap9 G W) (hα : AlphaLe G W (s + 1))
    (hs : s ≤ 6) (hBW : B ⊆ W) (hB : B.card = 8) (hq : Clq G B) : AlphaLe G (W \ B) s := by
  intro I hI hInd
  have hIW : I ⊆ W := hI.trans Finset.sdiff_subset
  have hIc : I.card ≤ s + 1 := hα I hIW hInd
  set T := I.biUnion (fun x => B.filter (G.Adj x)) with hT
  have hTc : T.card ≤ I.card := by
    calc T.card ≤ ∑ x ∈ I, (B.filter (G.Adj x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ I, 1 := Finset.sum_le_sum (fun x hx => by
          rw [← dg_eq_card]
          exact hA.dg_clq8_le_one hBW hB hq (hIW hx) (Finset.mem_sdiff.mp (hI hx)).2)
      _ = I.card := by simp
  obtain ⟨b, hbB, hbT⟩ : ∃ b ∈ B, b ∉ T := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (show B ⊆ T from hcon)
    omega
  have hbI : b ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 hbB
  have hInd' : Indep G (insert b I) := by
    refine indep_insert hInd (fun x hx hadj => hbT ?_)
    rw [hT, Finset.mem_biUnion]
    exact ⟨x, hx, Finset.mem_filter.mpr ⟨hbB, hadj.symm⟩⟩
  have := hα _ (Finset.insert_subset (hBW hbB) hIW) hInd'
  rw [Finset.card_insert_of_notMem hbI] at this
  omega

lemma peel8_P {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 8) (hq : Clq G B) :
    P G (W \ B) + 56 ≤ P G W := by
  have := P_union (G := G) (Finset.disjoint_sdiff : Disjoint B (W \ B))
  rw [Finset.union_sdiff_of_subset hBW, P_of_clq hq, hB] at this
  omega

lemma peel8_card {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 8) :
    (W \ B).card + 8 = W.card := by
  have := Finset.card_sdiff_add_card_eq_card hBW
  omega

/-! ### Minimum-degree accounting -/

/-- The doubled upper bound on the edges inside the neighbourhood of a minimum-degree vertex. -/
def pnMax (d : ℕ) : ℕ := if d < 7 then d * (d - 1) else if d = 7 then 40 else 3 * d * (d - 1) / 4

/-- The doubled gain from deleting a closed neighbourhood of a minimum-degree vertex. -/
def gain (d : ℕ) : ℕ := 2 * (d * d) - pnMax d

/-- Some `q`-subset of `W` carries at least the average share of the edges. -/
lemma exists_subset_avg_ge (W : Finset V) (q : ℕ) (hq : q ≤ W.card) :
    ∃ S ⊆ W, S.card = q ∧
      (q * (q - 1) - P G S) * (W.card * (W.card - 1)) ≤
        (W.card * (W.card - 1) - P G W) * (q * (q - 1)) := by
  obtain ⟨S, hSW, hSc, hS⟩ := exists_subset_avg (G := Gᶜ) W q hq
  refine ⟨S, hSW, hSc, ?_⟩
  have h1 := P_add_P_compl (G := G) S
  have h2 := P_add_P_compl (G := G) W
  rw [hSc] at h1
  have e1 : q * (q - 1) - P G S = P Gᶜ S := by omega
  have e2 : W.card * (W.card - 1) - P G W = P Gᶜ W := by omega
  rw [e1, e2]; exact hS

lemma pn_le_pnMax {v : V} {W : Finset V} (hv : v ∈ W) (hA : Cap9 G W) (hK : ¬ HasK8 G W) :
    P G (nb G v W) ≤ pnMax (dg G v W) := by
  set d := dg G v W with hd
  have hNc : (nb G v W).card = d := card_nb v W
  have hle := P_le (G := G) (nb G v W)
  rw [hNc] at hle
  unfold pnMax
  split_ifs with h7 h7'
  · exact hle
  · -- `N` is not a clique, else `N ∪ {v}` is an eight-clique
    by_contra hgt
    push Not at hgt
    have hev := P_even (G := G) (nb G v W)
    rw [h7'] at hle hNc
    have hq : Clq G (nb G v W) := clq_of_P (by rw [hNc]; obtain ⟨k, hk⟩ := hev; omega)
    have hvN := v_not_mem_nb (G := G) v W
    have hq' : Clq G (insert v (nb G v W)) :=
      clq_insert hq (fun x hx _ => (mem_nb.mp hx).2)
    exact hK ⟨insert v (nb G v W), Finset.insert_subset hv (nb_subset v W),
      by rw [Finset.card_insert_of_notMem hvN, hNc], hq'⟩
  · -- average the cap over eight-subsets of `N`
    have h8 : 8 ≤ (nb G v W).card := by omega
    obtain ⟨S, hSN, hSc, hS⟩ := exists_subset_avg_ge (G := G) (nb G v W) 8 h8
    have hvS : v ∉ S := fun h => v_not_mem_nb v W (hSN h)
    have h9 : (insert v S).card = 9 := by rw [Finset.card_insert_of_notMem hvS, hSc]
    have hcap := hA _ (Finset.insert_subset hv ((hSN.trans (nb_subset v W)))) h9
    rw [P_insert hvS] at hcap
    have hdvS : dg G v S = 8 := by
      rw [dg_eq_card_of_clq (fun x hx => (mem_nb.mp (hSN hx)).2), hSc]
    rw [hdvS] at hcap
    rw [hNc] at hS
    have hPS : P G S ≤ 42 := by omega
    have h14 : 14 * (d * (d - 1)) ≤ (d * (d - 1) - P G (nb G v W)) * 56 := by
      have : 14 ≤ 8 * (8 - 1) - P G S := by omega
      calc 14 * (d * (d - 1)) ≤ (8 * (8 - 1) - P G S) * (d * (d - 1)) :=
            Nat.mul_le_mul_right _ this
        _ ≤ _ := hS
    have h4 : P G (nb G v W) * 4 ≤ 3 * (d * (d - 1)) := by
      generalize d * (d - 1) = X at *
      generalize P G (nb G v W) = pN at *
      omega
    have e3 : 3 * d * (d - 1) = 3 * (d * (d - 1)) := by ring
    rw [e3]
    omega

/-- The accounting step: `P(nn) + gain d ≤ P W` for a minimum-degree vertex. -/
lemma accounting8 {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W)
    (hA : Cap9 G W) (hK : ¬ HasK8 G W) :
    P G (nn G v W) + gain (dg G v W) ≤ P G W := by
  have h1 := mindeg_sum (G := G) hv hmin
  have h2 := pn_le_pnMax (G := G) hv hA hK
  have h3 := P_le (G := G) (nb G v W)
  rw [card_nb] at h3
  rw [P_split (G := G) hv]
  unfold gain
  generalize dg G v W = d at *
  generalize P G (nb G v W) = pN at *
  omega

/-- Plain accounting for arbitrary graphs, with the gain `d(d+1)`. -/
lemma accounting0 {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W) :
    P G (nn G v W) + dg G v W * (dg G v W + 1) ≤ P G W := by
  have := accounting (G := G) hv hmin
  have e : dg G v W * (dg G v W + 1) = 2 * dg G v W + dg G v W * (dg G v W - 1) := by
    rcases dg G v W with _ | d
    · simp
    · simp; ring
  omega

end Erdos617.R8

-- ===== R8/Table.lean =====

/-!
# Erdős Problem 617, r = 8: recursive edge floors

A floor table is a list indexed by the number of vertices `m`: `none` says that no vertex set of
the family has `m` vertices, `some b` says that every such set spans at least `b` doubled edges.
`step_sound` proves one row from the previous one by deleting the closed neighbourhood of a
minimum-degree vertex; the concrete rows are checked by `decide`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The claim an entry makes about a doubled edge count. -/
def Ok : Option ℕ → ℕ → Prop
  | none, _ => False
  | some b, p => b ≤ p

variable (G) in
/-- A table holds for a family of vertex sets. -/
def Holds (Fam : Finset V → Prop) (t : List (Option ℕ)) : Prop :=
  ∀ W, Fam W → Ok (t.getD W.card (some 0)) (P G W)

/-- The minimum of a list, `none` for the empty list. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | x :: xs => some (match minOpt xs with
      | none => x
      | some y => min x y)

lemma minOpt_le {l : List ℕ} {x : ℕ} (hx : x ∈ l) : ∃ y, minOpt l = some y ∧ y ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨_, rfl, ?_⟩
      cases minOpt l <;> simp
    · obtain ⟨y, hy, hyx⟩ := ih hx
      refine ⟨_, rfl, ?_⟩
      rw [hy]; simp; omega

/-- The value of the deletion step at `m` vertices. -/
def stepVal (g : ℕ → ℕ) (prev : List (Option ℕ)) (m : ℕ) : Option ℕ :=
  if m = 0 then some 0 else
    minOpt ((List.range m).filterMap (fun d =>
      (prev.getD (m - 1 - d) (some 0)).map (fun b => max (b + g d) (m * d + m * d % 2))))

/-- The entry-wise check of a row against the previous row. -/
def rowCheck (g : ℕ → ℕ) (prev cur : List (Option ℕ)) (emptyAt : ℕ → Bool) : Bool :=
  decide (cur.length ≤ 66) && (List.range 66).all fun m =>
    match cur.getD m (some 0) with
    | none => emptyAt m || (stepVal g prev m).isNone
    | some c => match stepVal g prev m with
      | none => true
      | some v => decide (c ≤ v)

lemma ok_mono {o : Option ℕ} {p q : ℕ} (h : Ok o p) (hpq : p ≤ q) : Ok o q := by
  cases o with
  | none => exact h
  | some b => exact le_trans h hpq

/-- The value of the step bounds `P W` from below. -/
lemma stepVal_bound {g : ℕ → ℕ} {prev : List (Option ℕ)} (FamP FamC : Finset V → Prop)
    (hprev : Holds G FamP prev)
    (hnn : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) → FamP (nn G x W))
    (hacc : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) →
      P G (nn G x W) + g (dg G x W) ≤ P G W)
    {W : Finset V} (hW : FamC W) :
    ∃ v, stepVal g prev W.card = some v ∧ v ≤ P G W := by
  by_cases h0 : W.card = 0
  · exact ⟨0, by simp [stepVal, h0], Nat.zero_le _⟩
  have hne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hmin⟩ := exists_mindeg (G := G) hne
  have hsplit := card_split (G := G) hx
  have hU := hprev _ (hnn W hW x hx hmin)
  have hUc : (nn G x W).card = W.card - 1 - dg G x W := by omega
  rw [hUc] at hU
  have hacc' := hacc W hW x hx hmin
  have hmd := mindeg_le (G := G) hx hmin
  have hev := P_even (G := G) W
  cases hb : prev.getD (W.card - 1 - dg G x W) (some 0) with
  | none => rw [hb] at hU; exact hU.elim
  | some b =>
    rw [hb] at hU
    have hU' : b ≤ P G (nn G x W) := hU
    set m := W.card
    set d := dg G x W
    have hmem : max (b + g d) (m * d + m * d % 2) ∈ (List.range m).filterMap (fun d =>
        (prev.getD (m - 1 - d) (some 0)).map (fun b => max (b + g d) (m * d + m * d % 2))) := by
      rw [List.mem_filterMap]
      exact ⟨d, List.mem_range.mpr (by omega), by rw [hb]; rfl⟩
    obtain ⟨y, hy, hyle⟩ := minOpt_le hmem
    refine ⟨y, by unfold stepVal; rw [if_neg h0]; exact hy, le_trans hyle ?_⟩
    have h2 : m * d + m * d % 2 ≤ P G W := by
      obtain ⟨k, hk⟩ := hev
      omega
    exact max_le (by omega) h2

/-- Soundness of a checked row. -/
theorem step_sound {g : ℕ → ℕ} {prev cur : List (Option ℕ)} {emptyAt : ℕ → Bool}
    (FamP FamC : Finset V → Prop) (hcheck : rowCheck g prev cur emptyAt = true)
    (hprev : Holds G FamP prev)
    (hnn : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) → FamP (nn G x W))
    (hacc : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) →
      P G (nn G x W) + g (dg G x W) ≤ P G W)
    (hempty : ∀ W, FamC W → emptyAt W.card = true → False) :
    Holds G FamC cur := by
  intro W hW
  unfold rowCheck at hcheck
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨hlen, hcheck⟩ := hcheck
  obtain ⟨v, hv, hvP⟩ := stepVal_bound FamP FamC hprev hnn hacc hW
  by_cases hm : W.card < 66
  · have hc := List.all_eq_true.mp hcheck W.card (List.mem_range.mpr hm)
    cases hcur : cur.getD W.card (some 0) with
    | none =>
      rw [hcur] at hc
      simp only [Bool.or_eq_true] at hc
      rcases hc with he | hn
      · exact (hempty W hW he).elim
      · rw [hv] at hn; simp at hn
    | some c =>
      rw [hcur, hv] at hc
      simp only [decide_eq_true_eq] at hc
      exact le_trans hc hvP
  · have : cur.getD W.card (some 0) = some 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [this]; exact Nat.zero_le _

def row0 : List (Option ℕ) := [some 0, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row1 : List (Option ℕ) := [some 0, some 0, some 2, some 6, some 12, some 20, some 30, some 42, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row2 : List (Option ℕ) := [some 0, some 0, some 0, some 2, some 4, some 8, some 12, some 18, some 24, some 32, some 40, some 50, some 60, some 72, some 84, some 106, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row3 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 10, some 14, some 18, some 24, some 30, some 36, some 44, some 52, some 60, some 70, some 80, some 90, some 102, some 114, some 126, some 148, some 182, some 212, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row4 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 12, some 16, some 20, some 24, some 30, some 36, some 42, some 48, some 56, some 64, some 72, some 80, some 90, some 100, some 110, some 120, some 132, some 144, some 156, some 168, some 190, some 210, some 240, some 268, some 298, some 320, some 350, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row5 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 14, some 18, some 22, some 26, some 30, some 36, some 42, some 48, some 54, some 60, some 68, some 76, some 84, some 92, some 100, some 110, some 120, some 130, some 140, some 150, some 162, some 174, some 186, some 198, some 210, some 232, some 252, some 268, some 298, some 326, some 354, some 378, some 406, some 428, some 453, some 483, some 518, some 576, some 638, some 700, some 766, some 832, some 902, some 972, some 1046, some 1120, some 1198, some 1276, some 1358, some 1440, some 1526, some 1612, some 1702, some 1792, some 1886]

def row6 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 16, some 20, some 24, some 28, some 32, some 36, some 42, some 48, some 54, some 60, some 66, some 72, some 80, some 88, some 96, some 104, some 112, some 120, some 130, some 140, some 150, some 160, some 170, some 180, some 192, some 204, some 216, some 228, some 240, some 252, some 274, some 294, some 310, some 326, some 356, some 384, some 412, some 436, some 462, some 486, some 511, some 536, some 561, some 586, some 616, some 643, some 678, some 720, some 765, some 806, some 859, some 896, some 956]

def row7 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 14, some 18, some 22, some 26, some 30, some 34, some 38, some 42, some 48, some 54, some 60, some 66, some 72, some 78, some 84, some 92, some 100, some 108, some 116, some 124, some 132, some 140, some 150, some 160, some 170, some 180, some 190, some 200, some 210, some 222, some 234, some 246, some 258, some 270, some 282, some 294, some 316, some 336, some 352, some 368, some 384, some 414, some 442, some 470, some 494, some 520, some 544, some 569, some 594, some 619, some 644, some 669]

def row3gen : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 10, some 14, some 18, some 24, some 30, some 36, some 44, some 52, some 60, some 70, some 80, some 90, some 102, some 114, some 126, some 148, some 164, some 192, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def trow1 : List (Option ℕ) := [some 0, some 0, some 2, some 6, some 12, some 20, some 30, some 42, some 56, some 72, some 90, some 110, some 132, some 156, some 182, some 210, some 240, some 272, some 306, some 342, some 380, some 420, some 462, some 506, some 552, some 600, some 650, some 702, some 756, some 812, some 870, some 930, some 992, some 1056, some 1122, some 1190, some 1260, some 1332, some 1406, some 1482, some 1560, some 1640, some 1722, some 1806, some 1892, some 1980, some 2070, some 2162, some 2256, some 2352, some 2450, some 2550, some 2652, some 2756, some 2862, some 2970, some 3080, some 3192, some 3306, some 3422, some 3540, some 3660, some 3782, some 3906, some 4032, some 4160]

def trow2 : List (Option ℕ) := [some 0, some 0, some 0, some 2, some 4, some 8, some 12, some 18, some 24, some 32, some 40, some 50, some 60, some 72, some 84, some 98, some 112, some 128, some 144, some 162, some 180, some 200, some 220, some 242, some 264, some 288, some 312, some 338, some 364, some 392, some 420, some 450, some 480, some 512, some 544, some 578, some 612, some 648, some 684, some 722, some 760, some 800, some 840, some 882, some 924, some 968, some 1012, some 1058, some 1104, some 1152, some 1200, some 1250, some 1300, some 1352, some 1404, some 1458, some 1512, some 1568, some 1624, some 1682, some 1740, some 1800, some 1860, some 1922, some 1984, some 2048]

def trow3 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 10, some 14, some 18, some 24, some 30, some 36, some 44, some 52, some 60, some 70, some 80, some 90, some 102, some 114, some 126, some 140, some 154, some 168, some 184, some 200, some 216, some 234, some 252, some 270, some 290, some 310, some 330, some 352, some 374, some 396, some 420, some 444, some 468, some 494, some 520, some 546, some 574, some 602, some 630, some 660, some 690, some 720, some 752, some 784, some 816, some 850, some 884, some 918, some 954, some 990, some 1026, some 1064, some 1102, some 1140, some 1180, some 1220, some 1260, some 1302, some 1344]

def trow4 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 12, some 16, some 20, some 24, some 30, some 36, some 42, some 48, some 56, some 64, some 72, some 80, some 90, some 100, some 110, some 120, some 132, some 144, some 156, some 168, some 182, some 196, some 210, some 224, some 240, some 256, some 272, some 288, some 306, some 324, some 342, some 360, some 380, some 400, some 420, some 440, some 462, some 484, some 506, some 528, some 552, some 576, some 600, some 624, some 650, some 676, some 702, some 728, some 756, some 784, some 812, some 840, some 870, some 900, some 930, some 960, some 992]

def trow5 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 14, some 18, some 22, some 26, some 30, some 36, some 42, some 48, some 54, some 60, some 68, some 76, some 84, some 92, some 100, some 110, some 120, some 130, some 140, some 150, some 162, some 174, some 186, some 198, some 210, some 224, some 238, some 252, some 266, some 280, some 296, some 312, some 328, some 344, some 360, some 378, some 396, some 414, some 432, some 450, some 470, some 490, some 510, some 530, some 550, some 572, some 594, some 616, some 638, some 660, some 684, some 708, some 732, some 756, some 780]

def trow6 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 16, some 20, some 24, some 28, some 32, some 36, some 42, some 48, some 54, some 60, some 66, some 72, some 80, some 88, some 96, some 104, some 112, some 120, some 130, some 140, some 150, some 160, some 170, some 180, some 192, some 204, some 216, some 228, some 240, some 252, some 266, some 280, some 294, some 308, some 322, some 336, some 352, some 368, some 384, some 400, some 416, some 432, some 450, some 468, some 486, some 504, some 522, some 540, some 560, some 580, some 600, some 620, some 640]

def trow7 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 14, some 18, some 22, some 26, some 30, some 34, some 38, some 42, some 48, some 54, some 60, some 66, some 72, some 78, some 84, some 92, some 100, some 108, some 116, some 124, some 132, some 140, some 150, some 160, some 170, some 180, some 190, some 200, some 210, some 222, some 234, some 246, some 258, some 270, some 282, some 294, some 308, some 322, some 336, some 350, some 364, some 378, some 392, some 408, some 424, some 440, some 456, some 472, some 488, some 504, some 522, some 540]

def trow8 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 14, some 16, some 20, some 24, some 28, some 32, some 36, some 40, some 44, some 48, some 54, some 60, some 66, some 72, some 78, some 84, some 90, some 96, some 104, some 112, some 120, some 128, some 136, some 144, some 152, some 160, some 170, some 180, some 190, some 200, some 210, some 220, some 230, some 240, some 252, some 264, some 276, some 288, some 300, some 312, some 324, some 336, some 350, some 364, some 378, some 392, some 406, some 420, some 434, some 448, some 464]

end Erdos617.R8

-- ===== R8/Floors.lean =====

/-!
# Erdős Problem 617, r = 8: the edge floors

The family `Fam a`: vertex sets of the target colour with the nine-set cap, the colour density,
independence number at most `a` and no eight-clique. Given the emptiness results of the ladder
and the two imported floors on 23 and 24 vertices, the rows of `Table.lean` hold for these
families.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The Turán floor for independence number eight, doubled. -/
def t8 (n : ℕ) : ℕ := (trow8.getD n (some 0)).getD 0

variable (G) in
/-- Colour density: the other seven colours each span at least `t8 |S| / 2` edges in `S`. -/
def Dens (W : Finset V) : Prop := ∀ S ⊆ W, P G S + 7 * t8 S.card ≤ S.card * (S.card - 1)

lemma Dens.mono {W W' : Finset V} (h : Dens G W) (hW : W' ⊆ W) : Dens G W' :=
  fun S hS => h S (hS.trans hW)

variable (G) in
/-- The family of the recursion. -/
def Fam (a : ℕ) (W : Finset V) : Prop :=
  Cap9 G W ∧ Dens G W ∧ AlphaLe G W a ∧ ¬ HasK8 G W

lemma getD_of_length_le {l : List (Option ℕ)} {m : ℕ} (h : l.length ≤ m) :
    l.getD m (some 0) = some 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

lemma fam_nn {a : ℕ} {W : Finset V} (hW : Fam G (a + 1) W) {x : V} (hx : x ∈ W) :
    Fam G a (nn G x W) :=
  ⟨hW.1.mono (nn_subset x W), hW.2.1.mono (nn_subset x W), alpha_nn hx hW.2.2.1,
    fun h => hW.2.2.2 (h.mono (nn_subset x W))⟩

lemma fam_acc {a : ℕ} {W : Finset V} (hW : Fam G a W) {x : V} (hx : x ∈ W)
    (hmin : ∀ y ∈ W, dg G x W ≤ dg G y W) : P G (nn G x W) + gain (dg G x W) ≤ P G W :=
  accounting8 hx hmin hW.1 hW.2.2.2

lemma holds_row1 : Holds G (Fam G 1) row1 := by
  intro W hW
  have hq : Clq G W := by
    intro x hx y hy hxy
    by_contra hn
    have hI : Indep G {x, y} := by
      intro u hu w hw huw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact absurd rfl huw
      · exact hn
      · exact fun h => hn h.symm
      · exact absurd rfl huw
    have := hW.2.2.1 {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) hI
    rw [Finset.card_pair hxy] at this; omega
  have hm : W.card ≤ 7 := by
    by_contra h
    obtain ⟨B, hBW, hBc⟩ := Finset.exists_subset_card_eq (s := W) (n := 8) (by omega)
    exact hW.2.2.2 ⟨B, hBW, hBc, hq.mono hBW⟩
  have hP := P_of_clq hq
  have key : ∀ m ≤ 7, row1.getD m (some 0) = some (m * (m - 1)) := by decide
  rw [key _ hm, hP]
  exact le_rfl

section floors

variable (E2 : ∀ W : Finset V, Fam G 2 W → 16 ≤ W.card → False)
  (E3 : ∀ W : Finset V, Fam G 3 W → 25 ≤ W.card → False)
  (E4 : ∀ W : Finset V, Fam G 4 W → 36 ≤ W.card → False)
  (F23 : ∀ W : Finset V, Fam G 3 W → W.card = 23 → 182 ≤ P G W)
  (F24 : ∀ W : Finset V, Fam G 3 W → W.card = 24 → 212 ≤ P G W)

include E2 in
lemma holds_row2 : Holds G (Fam G 2) row2 :=
  step_sound (Fam G 1) (Fam G 2) (by decide : rowCheck gain row1 row2 (fun m => decide (16 ≤ m)) = true)
    holds_row1 (fun W hW x hx _ => fam_nn hW hx) (fun W hW x hx hmin => fam_acc hW hx hmin)
    (fun W hW he => E2 W hW (by simpa using he))

include E2 E3 in
lemma holds_row3gen : Holds G (Fam G 3) row3gen :=
  step_sound (Fam G 2) (Fam G 3)
    (by decide : rowCheck gain row2 row3gen (fun m => decide (25 ≤ m)) = true)
    (holds_row2 E2) (fun W hW x hx _ => fam_nn hW hx) (fun W hW x hx hmin => fam_acc hW hx hmin)
    (fun W hW he => E3 W hW (by simpa using he))

include E2 E3 F23 F24 in
lemma holds_row3 : Holds G (Fam G 3) row3 := by
  intro W hW
  have hg := holds_row3gen E2 E3 W hW
  have key : ∀ m < 66, m ≠ 23 → m ≠ 24 → row3.getD m (some 0) = row3gen.getD m (some 0) := by
    decide
  by_cases h23 : W.card = 23
  · rw [h23]; exact F23 W hW h23
  by_cases h24 : W.card = 24
  · rw [h24]; exact F24 W hW h24
  by_cases hm : W.card < 66
  · rw [key _ hm h23 h24]; exact hg
  · rw [getD_of_length_le (by simp [row3]; omega)]; exact Nat.zero_le _

include E2 E3 E4 F23 F24 in
lemma holds_row4 : Holds G (Fam G 4) row4 :=
  step_sound (Fam G 3) (Fam G 4)
    (by decide : rowCheck gain row3 row4 (fun m => decide (36 ≤ m)) = true)
    (holds_row3 E2 E3 F23 F24) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => E4 W hW (by simpa using he))

include E2 E3 E4 F23 F24 in
lemma holds_row5 : Holds G (Fam G 5) row5 :=
  step_sound (Fam G 4) (Fam G 5) (by decide : rowCheck gain row4 row5 (fun _ => false) = true)
    (holds_row4 E2 E3 E4 F23 F24) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 E4 F23 F24 in
lemma holds_row6 : Holds G (Fam G 6) row6 :=
  step_sound (Fam G 5) (Fam G 6) (by decide : rowCheck gain row5 row6 (fun _ => false) = true)
    (holds_row5 E2 E3 E4 F23 F24) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 E4 F23 F24 in
lemma holds_row7 : Holds G (Fam G 7) row7 :=
  step_sound (Fam G 6) (Fam G 7) (by decide : rowCheck gain row6 row7 (fun _ => false) = true)
    (holds_row6 E2 E3 E4 F23 F24) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

end floors

end Erdos617.R8

-- ===== R8/Star.lean =====

/-!
# Erdős Problem 617, r = 8: the star of a degree-seven vertex in a triangle-free graph

Here `L` is a triangle-free graph on `B` with independence number at most seven in which every
nine vertices span at least seven edges (in the application, `L` is the complement of the
target colour). For a vertex `z` of degree seven with neighbourhood `N` and non-neighbourhood
`Q`, write `p b` for the number of neighbours of `b ∈ Q` in `N`. Vertices with `p b ≥ 4` are
*high*, the others *low*. At most six vertices are high and at most two are low.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]

variable (L) in
/-- Triangle-freeness on `B`. -/
def TriFree (B : Finset V) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ w ∈ B, L.Adj x y → L.Adj y w → L.Adj x w → False

variable (L) in
/-- Every nine vertices of `B` span at least seven edges. -/
def Low9 (B : Finset V) : Prop := ∀ S ⊆ B, S.card = 9 → 14 ≤ P L S

lemma dg_pos_of_adj' {b w : V} {S : Finset V} (hw : w ∈ S) (h : L.Adj b w) : 1 ≤ dg L b S := by
  rw [dg_eq_card]; exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, h⟩⟩

lemma dg_insert_of_notMem {b c : V} {S : Finset V} (hc : c ∉ S) :
    dg L b (insert c S) = dg L b S + (if L.Adj b c then 1 else 0) := by
  unfold dg; rw [Finset.sum_insert hc]; ring

section star

variable {B : Finset V} (hT : TriFree L B) (hα : AlphaLe L B 7) (h9 : Low9 L B)
  {z : V} (hz : z ∈ B) (hd : dg L z B = 7)

include hT hz in
lemma nb_indep : Indep L (nb L z B) := by
  intro x hx y hy hxy hadj
  rw [mem_nb] at hx hy
  exact hT z hz x hx.1 y hy.1 hx.2 hadj hy.2

include hd in
lemma card_nbz : (nb L z B).card = 7 := by rw [card_nb, hd]

lemma not_adj_of_mem_nn {b : V} (hb : b ∈ nn L z B) : ¬ L.Adj z b := (mem_nn.mp hb).2.2

include hT hz h9 hd in
/-- Two vertices of `Q` together with `N` form a nine-set. -/
lemma pair_bound {b c : V} (hb : b ∈ nn L z B) (hc : c ∈ nn L z B) (hbc : b ≠ c) :
    7 ≤ dg L b (nb L z B) + dg L c (nb L z B) + (if L.Adj b c then 1 else 0) := by
  have hbN : b ∉ nb L z B := fun h => Finset.disjoint_left.mp (disjoint_nb_nn z B) h hb
  have hcN : c ∉ nb L z B := fun h => Finset.disjoint_left.mp (disjoint_nb_nn z B) h hc
  have hbN' : b ∉ insert c (nb L z B) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hbc, hbN⟩
  have hS : insert b (insert c (nb L z B)) ⊆ B := by
    refine Finset.insert_subset (nn_subset z B hb) (Finset.insert_subset (nn_subset z B hc) ?_)
    exact nb_subset z B
  have hSc : (insert b (insert c (nb L z B))).card = 9 := by
    rw [Finset.card_insert_of_notMem hbN', Finset.card_insert_of_notMem hcN, card_nbz hd]
  have h := h9 _ hS hSc
  rw [P_insert hbN', P_insert hcN, P_of_indep (nb_indep hT hz)] at h
  rw [dg_insert_of_notMem hcN] at h
  omega


include hT in
/-- Two high vertices are not adjacent. -/
lemma high_nonadj {b c : V} (hb : b ∈ nn L z B) (hc : c ∈ nn L z B)
    (hpb : 4 ≤ dg L b (nb L z B)) (hpc : 4 ≤ dg L c (nb L z B)) (hdz : (nb L z B).card = 7) :
    ¬ L.Adj b c := by
  intro hbc
  rw [dg_eq_card] at hpb hpc
  have hlt : (nb L z B).card < ((nb L z B).filter (L.Adj b)).card +
      ((nb L z B).filter (L.Adj c)).card := by omega
  obtain ⟨w, hw⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hlt
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hw
  have hwB : w ∈ B := nb_subset z B hw.1.1
  exact hT b (nn_subset z B hb) c (nn_subset z B hc) w hwB hbc hw.2.2 hw.1.2

/-- The high vertices. -/
def highs (L : SimpleGraph V) [DecidableRel L.Adj] (z : V) (B : Finset V) : Finset V :=
  (nn L z B).filter (fun b => 4 ≤ dg L b (nb L z B))

/-- The low vertices. -/
def lows (L : SimpleGraph V) [DecidableRel L.Adj] (z : V) (B : Finset V) : Finset V :=
  (nn L z B).filter (fun b => ¬ 4 ≤ dg L b (nb L z B))

lemma card_highs_add_lows : (highs L z B).card + (lows L z B).card = (nn L z B).card :=
  Finset.card_filter_add_card_filter_not _

include hT hα hz hd in
lemma card_highs_le : (highs L z B).card ≤ 6 := by
  have hzH : z ∉ highs L z B := fun h => v_not_mem_nn z B (Finset.mem_filter.mp h).1
  have hI : Indep L (insert z (highs L z B)) := by
    refine indep_insert ?_ ?_
    · intro b hb c hc hbc
      rw [highs, Finset.mem_filter] at hb hc
      exact high_nonadj hT hb.1 hc.1 hb.2 hc.2 (card_nbz hd)
    · intro b hb
      exact not_adj_of_mem_nn (Finset.mem_filter.mp hb).1
  have hsub : insert z (highs L z B) ⊆ B :=
    Finset.insert_subset hz ((Finset.filter_subset _ _).trans (nn_subset z B))
  have := hα _ hsub hI
  rw [Finset.card_insert_of_notMem hzH] at this
  omega

include hT hz h9 hd in
/-- Two distinct low vertices are adjacent and both have exactly three neighbours in `N`. -/
lemma lows_pair {b c : V} (hb : b ∈ lows L z B) (hc : c ∈ lows L z B) (hbc : b ≠ c) :
    L.Adj b c ∧ dg L b (nb L z B) = 3 ∧ dg L c (nb L z B) = 3 := by
  rw [lows, Finset.mem_filter] at hb hc
  have := pair_bound hT h9 hz hd hb.1 hc.1 hbc
  by_cases hadj : L.Adj b c
  · rw [if_pos hadj] at this; exact ⟨hadj, by omega, by omega⟩
  · rw [if_neg hadj] at this; omega

include hT hz h9 hd in
lemma card_lows_le : (lows L z B).card ≤ 2 := by
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (show 2 < (lows L z B).card by omega)
  have h1 := (lows_pair hT h9 hz hd ha hb hab).1
  have h2 := (lows_pair hT h9 hz hd hb hc hbc).1
  have h3 := (lows_pair hT h9 hz hd ha hc hac).1
  have hB : ∀ x ∈ lows L z B, x ∈ B := fun x hx => nn_subset z B (Finset.mem_filter.mp hx).1
  exact hT a (hB a ha) b (hB b hb) c (hB c hc) h1 h2 h3

include hT hα hz h9 hd in
/-- The non-neighbourhood of a degree-seven vertex has at most eight vertices. -/
lemma card_nn_le_eight : (nn L z B).card ≤ 8 := by
  have := card_highs_add_lows (L := L) (z := z) (B := B)
  have := card_highs_le hT hα hz hd
  have := card_lows_le hT h9 hz hd
  omega

include hT hz in
/-- Adjacent vertices have disjoint neighbourhoods in `N`. -/
lemma dg_add_le_of_adj {b c : V} (hb : b ∈ B) (hc : c ∈ B) (hbc : L.Adj b c) :
    dg L b (nb L z B) + dg L c (nb L z B) ≤ (nb L z B).card := by
  rw [dg_eq_card, dg_eq_card, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    exact hT b hb c hc w (nb_subset z B hw1.1) hbc hw2.2 hw1.2

include hT hα h9 hz in
/-- **The sixteen-vertex case.** A triangle-free 7-regular graph on 16 vertices with
independence number at most seven, in which every nine vertices span at least seven edges,
does not exist. -/
lemma no_regular16 (hB : B.card = 16) (hreg : ∀ x ∈ B, dg L x B = 7) : False := by
  have hd := hreg z hz
  have hsplit := card_split (G := L) hz
  have hQ : (nn L z B).card = 8 := by omega
  have hNc := card_nbz hd
  have hsum := card_highs_add_lows (L := L) (z := z) (B := B)
  have hH := card_highs_le hT hα hz hd
  have hLo := card_lows_le hT h9 hz hd
  have hHc : (highs L z B).card = 6 := by omega
  have hLoc : (lows L z B).card = 2 := by omega
  obtain ⟨x, y, hxy, hxyL⟩ := Finset.card_eq_two.mp hLoc
  have hxL : x ∈ lows L z B := by rw [hxyL]; simp
  have hyL : y ∈ lows L z B := by rw [hxyL]; simp
  obtain ⟨hadj, hpx, hpy⟩ := lows_pair hT h9 hz hd hxL hyL hxy
  have hxB : x ∈ B := nn_subset z B (Finset.mem_filter.mp hxL).1
  have hyB : y ∈ B := nn_subset z B (Finset.mem_filter.mp hyL).1
  have hHB : ∀ r ∈ highs L z B, r ∈ B := fun r hr => nn_subset z B (Finset.mem_filter.mp hr).1
  -- Q splits into highs and lows
  have hQsplit : nn L z B = highs L z B ∪ lows L z B := by
    rw [highs, lows, Finset.filter_union_filter_not_eq]
  have hdisj : Disjoint (highs L z B) (lows L z B) := by
    rw [highs, lows]; exact Finset.disjoint_filter_filter_not _ _ _
  -- the highs are independent
  have hHind : Indep L (highs L z B) := by
    intro b hb c hc hbc
    rw [highs, Finset.mem_filter] at hb hc
    exact high_nonadj hT hb.1 hc.1 hb.2 hc.2 hNc
  -- the nine-set `{z} ∪ Q` gives `P Q ≥ 14`
  have hzQ : z ∉ nn L z B := v_not_mem_nn z B
  have h9Q := h9 (insert z (nn L z B)) (Finset.insert_subset hz (nn_subset z B))
    (by rw [Finset.card_insert_of_notMem hzQ, hQ])
  rw [P_insert hzQ, dg_eq_zero_of (fun b hb => not_adj_of_mem_nn hb)] at h9Q
  -- P Q = 2 + 2 s
  set s := dg L x (highs L z B) + dg L y (highs L z B) with hs
  have hPQ : P L (nn L z B) = 2 + 2 * s := by
    rw [hQsplit, P_union hdisj, P_of_indep hHind, hxyL, cr_symm]
    have hPxy : P L ({x, y} : Finset V) = 2 := by
      rw [show ({x, y} : Finset V) = insert x {y} from rfl, P_insert (by simpa using hxy),
        P_singleton, dg_singleton, if_pos hadj]
    have hcr : cr L ({x, y} : Finset V) (highs L z B) = s := by
      unfold cr; rw [Finset.sum_pair hxy]
    rw [hPxy, hcr]
  have hs6 : 6 ≤ s := by omega
  -- each high meets at most one of x, y, and then has at most four neighbours in N
  have hhigh : ∀ r ∈ highs L z B, dg L r (nb L z B) + 3 * ((if L.Adj x r then 1 else 0) +
      (if L.Adj y r then 1 else 0)) ≤ 7 := by
    intro r hr
    have hrB := hHB r hr
    have hpr : dg L r (nb L z B) ≤ 7 := by rw [← hNc]; exact dg_le_card _ _
    by_cases hxr : L.Adj x r
    · have hyr : ¬ L.Adj y r := fun hyr => hT x hxB y hyB r hrB hadj hyr hxr
      have := dg_add_le_of_adj hT hz hxB hrB hxr
      rw [if_pos hxr, if_neg hyr]; omega
    · by_cases hyr : L.Adj y r
      · have := dg_add_le_of_adj hT hz hyB hrB hyr
        rw [if_neg hxr, if_pos hyr]; omega
      · rw [if_neg hxr, if_neg hyr]; omega
  have hHsum : ∑ r ∈ highs L z B, dg L r (nb L z B) + 3 * s ≤ 42 := by
    have := Finset.sum_le_sum hhigh
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at this
    simp only [Finset.sum_const, hHc, smul_eq_mul] at this
    have e : ∑ r ∈ highs L z B, (if L.Adj x r then 1 else 0) +
        ∑ r ∈ highs L z B, (if L.Adj y r then 1 else 0) = s := rfl
    omega
  -- the edges between N and Q, counted from N
  have hcrN : cr L (nb L z B) (nn L z B) = 42 := by
    unfold cr
    have : ∀ w ∈ nb L z B, dg L w (nn L z B) = 6 := by
      intro w hw
      have h1 := dg_split (G := L) hz hw
      have h2 : dg L w (nb L z B) = 0 :=
        dg_eq_zero_of (fun u hu => by
          by_cases hwu : w = u
          · subst hwu; exact L.irrefl
          · exact nb_indep hT hz w hw u hu hwu)
      have h3 := hreg w (nb_subset z B hw)
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hNc]
  -- and counted from Q
  have hcrQ : cr L (nn L z B) (nb L z B) ≤ 30 := by
    rw [hQsplit, cr_union_left hdisj, hxyL]
    unfold cr
    rw [Finset.sum_pair hxy, hpx, hpy]
    omega
  rw [cr_symm] at hcrN
  omega

include hT hα h9 hz hd in
/-- **Fifteen vertices.** If every degree is at most seven and some vertex has degree seven,
the graph has at most 50 edges. -/
lemma P_le_100_of_deg7 (hB : B.card = 15) (hΔ : ∀ x ∈ B, dg L x B ≤ 7) : P L B ≤ 100 := by
  have hsplit := card_split (G := L) hz
  have hQ : (nn L z B).card = 7 := by omega
  have hNc := card_nbz hd
  have hsum := card_highs_add_lows (L := L) (z := z) (B := B)
  have hH := card_highs_le hT hα hz hd
  have hLo := card_lows_le hT h9 hz hd
  have hHB : ∀ r ∈ highs L z B, r ∈ B := fun r hr => nn_subset z B (Finset.mem_filter.mp hr).1
  have hQsplit : nn L z B = highs L z B ∪ lows L z B := by
    rw [highs, lows, Finset.filter_union_filter_not_eq]
  have hdisj : Disjoint (highs L z B) (lows L z B) := by
    rw [highs, lows]; exact Finset.disjoint_filter_filter_not _ _ _
  have hHind : Indep L (highs L z B) := by
    intro b hb c hc hbc
    rw [highs, Finset.mem_filter] at hb hc
    exact high_nonadj hT hb.1 hc.1 hb.2 hc.2 hNc
  have hPB : P L B = P L (nn L z B) + 2 * cr L (nn L z B) (nb L z B) + 14 := by
    rw [P_split (G := L) hz, P_of_indep (nb_indep hT hz), hd, cr_symm]; ring
  have hpN : ∀ b, dg L b (nb L z B) ≤ 7 := fun b => by rw [← hNc]; exact dg_le_card _ _
  rcases (show (lows L z B).card = 1 ∨ (lows L z B).card = 2 by omega) with h1 | h2
  · -- one low vertex `x` and six highs
    obtain ⟨x, hxL⟩ := Finset.card_eq_one.mp h1
    have hxL' : x ∈ lows L z B := by rw [hxL]; simp
    have hxQ : x ∈ nn L z B := (Finset.mem_filter.mp hxL').1
    have hxB : x ∈ B := nn_subset z B hxQ
    have hHc : (highs L z B).card = 6 := by omega
    set s := dg L x (highs L z B) with hs
    set px := dg L x (nb L z B) with hpx
    have hPQ : P L (nn L z B) = 2 * s := by
      rw [hQsplit, hxL, P_union (by rw [← hxL]; exact hdisj), P_of_indep hHind, P_singleton,
        cr_symm, cr_singleton_left]; ring
    have hcrQ : cr L (nn L z B) (nb L z B) = ∑ r ∈ highs L z B, dg L r (nb L z B) + px := by
      rw [hQsplit, hxL, cr_union_left (by rw [← hxL]; exact hdisj), cr_singleton_left]
      rfl
    have hhigh : ∀ r ∈ highs L z B,
        dg L r (nb L z B) + px * (if L.Adj x r then 1 else 0) ≤ 7 := by
      intro r hr
      by_cases hxr : L.Adj x r
      · have := dg_add_le_of_adj hT hz hxB (hHB r hr) hxr
        rw [if_pos hxr]; omega
      · rw [if_neg hxr]; have := hpN r; omega
    have hHsum : ∑ r ∈ highs L z B, dg L r (nb L z B) + px * s ≤ 42 := by
      have := Finset.sum_le_sum hhigh
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
      simp only [Finset.sum_const, hHc, smul_eq_mul] at this
      exact this
    -- `x` has a neighbour in `N`, else `N ∪ {x}` is independent
    have hpx1 : 1 ≤ px := by
      by_contra h0
      have h0' : px = 0 := by omega
      have hxN : x ∉ nb L z B := fun h => Finset.disjoint_left.mp (disjoint_nb_nn z B) h hxQ
      have hI : Indep L (insert x (nb L z B)) := by
        refine indep_insert (nb_indep hT hz) (fun w hw hadj => ?_)
        have := dg_pos_of_adj' hw hadj
        omega
      have := hα _ (Finset.insert_subset hxB (nb_subset z B)) hI
      rw [Finset.card_insert_of_notMem hxN, hNc] at this; omega
    -- `x` has a high neighbour, else `{z, x} ∪ highs` is independent
    have hs1 : 1 ≤ s := by
      by_contra h0
      have h0' : s = 0 := by omega
      have hxH : x ∉ highs L z B := fun h => Finset.disjoint_left.mp hdisj h hxL'
      have hzxH : z ∉ insert x (highs L z B) := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => by subst h; exact v_not_mem_nn _ B hxQ,
          fun h => v_not_mem_nn z B (Finset.mem_filter.mp h).1⟩
      have hI : Indep L (insert z (insert x (highs L z B))) := by
        refine indep_insert (indep_insert hHind (fun w hw hadj => ?_)) (fun w hw => ?_)
        · have := dg_pos_of_adj' hw hadj; omega
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact not_adj_of_mem_nn hxQ
          · exact not_adj_of_mem_nn (Finset.mem_filter.mp hw).1
      have hsub : insert z (insert x (highs L z B)) ⊆ B :=
        Finset.insert_subset hz (Finset.insert_subset hxB (fun r hr => hHB r hr))
      have := hα _ hsub hI
      rw [Finset.card_insert_of_notMem hzxH, Finset.card_insert_of_notMem hxH, hHc] at this
      omega
    have hkey : s + px ≤ 1 + px * s := by
      obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      obtain ⟨p', hp'⟩ : ∃ p', px = p' + 1 := ⟨px - 1, by omega⟩
      rw [hs', hp']; nlinarith [Nat.zero_le (p' * s')]
    rw [hPB, hPQ, hcrQ]
    omega
  · -- two adjacent low vertices and five highs
    obtain ⟨x, y, hxy, hxyL⟩ := Finset.card_eq_two.mp h2
    have hxL : x ∈ lows L z B := by rw [hxyL]; simp
    have hyL : y ∈ lows L z B := by rw [hxyL]; simp
    obtain ⟨hadj, hpx, hpy⟩ := lows_pair hT h9 hz hd hxL hyL hxy
    have hxB : x ∈ B := nn_subset z B (Finset.mem_filter.mp hxL).1
    have hyB : y ∈ B := nn_subset z B (Finset.mem_filter.mp hyL).1
    have hHc : (highs L z B).card = 5 := by omega
    set s := dg L x (highs L z B) + dg L y (highs L z B) with hs
    have hPQ : P L (nn L z B) = 2 + 2 * s := by
      rw [hQsplit, P_union hdisj, P_of_indep hHind, hxyL, cr_symm]
      have hPxy : P L ({x, y} : Finset V) = 2 := by
        rw [show ({x, y} : Finset V) = insert x {y} from rfl, P_insert (by simpa using hxy),
          P_singleton, dg_singleton, if_pos hadj]
      have hcr : cr L ({x, y} : Finset V) (highs L z B) = s := by
        unfold cr; rw [Finset.sum_pair hxy]
      rw [hPxy, hcr]
    have hhigh : ∀ r ∈ highs L z B, dg L r (nb L z B) + 3 * ((if L.Adj x r then 1 else 0) +
        (if L.Adj y r then 1 else 0)) ≤ 7 := by
      intro r hr
      have hrB := hHB r hr
      have hpr := hpN r
      by_cases hxr : L.Adj x r
      · have hyr : ¬ L.Adj y r := fun hyr => hT x hxB y hyB r hrB hadj hyr hxr
        have := dg_add_le_of_adj hT hz hxB hrB hxr
        rw [if_pos hxr, if_neg hyr]; omega
      · by_cases hyr : L.Adj y r
        · have := dg_add_le_of_adj hT hz hyB hrB hyr
          rw [if_neg hxr, if_pos hyr]; omega
        · rw [if_neg hxr, if_neg hyr]; omega
    have hHsum : ∑ r ∈ highs L z B, dg L r (nb L z B) + 3 * s ≤ 35 := by
      have := Finset.sum_le_sum hhigh
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at this
      simp only [Finset.sum_const, hHc, smul_eq_mul] at this
      have e : ∑ r ∈ highs L z B, (if L.Adj x r then 1 else 0) +
          ∑ r ∈ highs L z B, (if L.Adj y r then 1 else 0) = s := rfl
      omega
    have hcrQ : cr L (nn L z B) (nb L z B) = 6 + ∑ r ∈ highs L z B, dg L r (nb L z B) := by
      rw [hQsplit, cr_union_left hdisj, hxyL]
      unfold cr
      rw [Finset.sum_pair hxy, hpx, hpy]; ring
    rw [hPB, hPQ, hcrQ]
    omega

end star

end Erdos617.R8

-- ===== R8/Ladder.lean =====

/-!
# Erdős Problem 617, r = 8: the ladder

No set of the family has independence number at most two and 16 vertices, independence number
at most three and 25 vertices, or independence number at most four and 36 vertices. The first
case is the equality case of the counting: the complement is then 7-regular and triangle-free,
which `no_regular16` excludes.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Fam.mono {a : ℕ} {W W' : Finset V} (h : Fam G a W) (hW : W' ⊆ W) : Fam G a W' :=
  ⟨h.1.mono hW, h.2.1.mono hW, h.2.2.1.mono hW, fun hk => h.2.2.2 (hk.mono hW)⟩

lemma Fam.exists_card {a : ℕ} {W : Finset V} (h : Fam G a W) {n : ℕ} (hn : n ≤ W.card) :
    ∃ W' ⊆ W, W'.card = n ∧ Fam G a W' := by
  obtain ⟨W', hW', hc⟩ := Finset.exists_subset_card_eq hn
  exact ⟨W', hW', hc, h.mono hW'⟩

/-- A lower bound on every degree gives a lower bound on `P`. -/
lemma P_ge_of_dg {W : Finset V} {d : ℕ} (h : ∀ x ∈ W, d ≤ dg G x W) : W.card * d ≤ P G W := by
  rw [P_eq_sum]
  calc W.card * d = ∑ _x ∈ W, d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum h

lemma t8_16 : t8 16 = 16 := by decide
lemma t8_25 : t8 25 = 54 := by decide
lemma t8_36 : t8 36 = 128 := by decide

theorem empty2 (W : Finset V) (hW : Fam G 2 W) (hc : 16 ≤ W.card) : False := by
  obtain ⟨W, -, hc, hW⟩ := hW.exists_card hc
  obtain ⟨hA, hD, hα, hK⟩ := hW
  -- every vertex has at least eight neighbours
  have hdg : ∀ x ∈ W, 8 ≤ dg G x W := by
    intro x hx
    have hq := nn_clq hx hα
    have : (nn G x W).card ≤ 7 := by
      by_contra h
      obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := nn G x W) (n := 8) (by omega)
      exact hK ⟨B, hB.trans (nn_subset x W), hBc, hq.mono hB⟩
    have := card_split (G := G) hx
    omega
  have hP := P_ge_of_dg hdg
  have hDW := hD W subset_rfl
  rw [hc, t8_16] at hDW
  rw [hc] at hP
  -- so every degree is exactly eight
  have hdg8 : ∀ x ∈ W, dg G x W = 8 := by
    intro x hx
    by_contra hne
    have hlt : ∑ _y ∈ W, 8 < ∑ y ∈ W, dg G y W :=
      Finset.sum_lt_sum hdg ⟨x, hx, by have := hdg x hx; omega⟩
    rw [Finset.sum_const, smul_eq_mul, hc, ← P_eq_sum] at hlt
    omega
  -- the complement
  have hreg : ∀ x ∈ W, dg Gᶜ x W = 7 := by
    intro x hx
    have := dg_add_dg_compl (G := G) hx
    rw [hdg8 x hx, hc] at this; omega
  have hT : TriFree Gᶜ W := by
    intro x hx y hy w hw hxy hyw hxw
    have hI : Indep G {x, y, w} := by
      rw [← clq_compl_iff]
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | assumption | exact SimpleGraph.Adj.symm ‹_›
    have hne1 : x ≠ y := Gᶜ.ne_of_adj hxy
    have hne2 : y ≠ w := Gᶜ.ne_of_adj hyw
    have hne3 : x ≠ w := Gᶜ.ne_of_adj hxw
    have := hα _ (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption) hI
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne3]),
      Finset.card_insert_of_notMem (by simp [hne2]), Finset.card_singleton] at this
    omega
  have hαL : AlphaLe Gᶜ W 7 := by
    intro S hS hI
    rw [indep_compl_iff] at hI
    by_contra h
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := S) (n := 8) (by omega)
    exact hK ⟨B, hB.trans hS, hBc, hI.mono hB⟩
  have h9 : Low9 Gᶜ W := by
    intro S hS hSc
    have h1 := hA S hS hSc
    have h2 := P_add_P_compl (G := G) S
    rw [hSc] at h2
    omega
  obtain ⟨z, hz⟩ : W.Nonempty := Finset.card_pos.mp (by omega)
  exact no_regular16 hT hαL h9 hz hc hreg

/-- One ladder step: if no set of level `a` has `n` vertices, every vertex of a level-`a+1` set
misses fewer than `n` others. -/
lemma dg_ge_of_empty {a n : ℕ} (E : ∀ W : Finset V, Fam G a W → n ≤ W.card → False)
    {W : Finset V} (hW : Fam G (a + 1) W) : ∀ x ∈ W, W.card - n ≤ dg G x W := by
  intro x hx
  have h1 : (nn G x W).card < n := by
    by_contra h; exact E _ (fam_nn hW hx) (by omega)
  have := card_split (G := G) hx
  omega

theorem empty3 (W : Finset V) (hW : Fam G 3 W) (hc : 25 ≤ W.card) : False := by
  obtain ⟨W, -, hc, hW⟩ := hW.exists_card hc
  have hdg := dg_ge_of_empty (a := 2) (n := 16) empty2 hW
  rw [hc] at hdg
  have hP := P_ge_of_dg hdg
  have hDW := hW.2.1 W subset_rfl
  rw [hc, t8_25] at hDW
  rw [hc] at hP
  omega

theorem empty4 (W : Finset V) (hW : Fam G 4 W) (hc : 36 ≤ W.card) : False := by
  obtain ⟨W, -, hc, hW⟩ := hW.exists_card hc
  have hdg := dg_ge_of_empty (a := 3) (n := 25) empty3 hW
  rw [hc] at hdg
  have hP := P_ge_of_dg hdg
  have hDW := hW.2.1 W subset_rfl
  rw [hc, t8_36] at hDW
  rw [hc] at hP
  omega

end Erdos617.R8

-- ===== R8/Cover.lean =====

/-!
# Erdős Problem 617, r = 8: the cover endgame

`L` is triangle-free on `B` (fifteen vertices), has independence number at most seven, and
every nine vertices span at least seven edges. Let `I ⊆ B` be an independent seven-set and
`C = B \ I`. For `c ∈ C` write `q c` for the number of neighbours of `c` in `I`; `c` is *high*
if `q c ≥ 4` and *low* otherwise. If `L` has at least 50 edges on `B` and at least five on `C`,
there is exactly one low vertex `ℓ`, it has a single neighbour `w₀` in `I`, and `w₀` has at most
two neighbours among the seven high vertices.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]

/-- Adjacent vertices of a triangle-free graph have disjoint neighbourhoods. -/
lemma dg_add_le_of_adj_on {B S : Finset V} (hT : TriFree L B) (hS : S ⊆ B) {b c : V}
    (hb : b ∈ B) (hc : c ∈ B) (hbc : L.Adj b c) : dg L b S + dg L c S ≤ S.card := by
  rw [dg_eq_card, dg_eq_card, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    exact hT b hb c hc w (hS hw1.1) hbc hw2.2 hw1.2

/-- High vertices outside `I`. -/
def hiI (L : SimpleGraph V) [DecidableRel L.Adj] (B I : Finset V) : Finset V :=
  (B \ I).filter (fun b => 4 ≤ dg L b I)

/-- Low vertices outside `I`. -/
def loI (L : SimpleGraph V) [DecidableRel L.Adj] (B I : Finset V) : Finset V :=
  (B \ I).filter (fun b => ¬ 4 ≤ dg L b I)

section cover

variable {B I : Finset V} (hT : TriFree L B) (hα : AlphaLe L B 7) (h9 : Low9 L B)
  (hIB : I ⊆ B) (hI : Indep L I) (hIc : I.card = 7)

include hα hIB hI hIc in
lemma one_le_dg_I {b : V} (hb : b ∈ B \ I) : 1 ≤ dg L b I := by
  by_contra h0
  rw [Finset.mem_sdiff] at hb
  have hI' : Indep L (insert b I) :=
    indep_insert hI (fun w hw hadj => by have := dg_pos_of_adj' hw hadj; omega)
  have := hα _ (Finset.insert_subset hb.1 hIB) hI'
  rw [Finset.card_insert_of_notMem hb.2, hIc] at this
  omega

include h9 hIB hI hIc in
lemma pair_bound_I {b c : V} (hb : b ∈ B \ I) (hc : c ∈ B \ I) (hbc : b ≠ c) :
    7 ≤ dg L b I + dg L c I + (if L.Adj b c then 1 else 0) := by
  rw [Finset.mem_sdiff] at hb hc
  have hbN' : b ∉ insert c I := by
    rw [Finset.mem_insert, not_or]; exact ⟨hbc, hb.2⟩
  have hS : insert b (insert c I) ⊆ B :=
    Finset.insert_subset hb.1 (Finset.insert_subset hc.1 hIB)
  have hSc : (insert b (insert c I)).card = 9 := by
    rw [Finset.card_insert_of_notMem hbN', Finset.card_insert_of_notMem hc.2, hIc]
  have h := h9 _ hS hSc
  rw [P_insert hbN', P_insert hc.2, P_of_indep hI, dg_insert_of_notMem hc.2] at h
  omega

include hT hIB hIc in
lemma hiI_indep : Indep L (hiI L B I) := by
  intro b hb c hc hbc hadj
  rw [hiI, Finset.mem_filter, Finset.mem_sdiff] at hb hc
  have := dg_add_le_of_adj_on hT hIB hb.1.1 hc.1.1 hadj
  omega

include hT h9 hIB hI hIc in
lemma loI_pair {b c : V} (hb : b ∈ loI L B I) (hc : c ∈ loI L B I) (hbc : b ≠ c) :
    L.Adj b c ∧ dg L b I = 3 ∧ dg L c I = 3 := by
  rw [loI, Finset.mem_filter] at hb hc
  have := pair_bound_I h9 hIB hI hIc hb.1 hc.1 hbc
  by_cases hadj : L.Adj b c
  · rw [if_pos hadj] at this; exact ⟨hadj, by omega, by omega⟩
  · rw [if_neg hadj] at this; omega

include hT h9 hIB hI hIc in
lemma card_loI_le : (loI L B I).card ≤ 2 := by
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp (show 2 < (loI L B I).card by omega)
  have h1 := (loI_pair hT h9 hIB hI hIc ha hb hab).1
  have h2 := (loI_pair hT h9 hIB hI hIc hb hc hbc).1
  have h3 := (loI_pair hT h9 hIB hI hIc ha hc hac).1
  have hB : ∀ x ∈ loI L B I, x ∈ B := fun x hx =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  exact hT a (hB a ha) b (hB b hb) c (hB c hc) h1 h2 h3

include hT hα h9 hIB hI hIc in
/-- **Cover endgame.** -/
theorem cover_end (hB : B.card = 15) (hP : 100 ≤ P L B) (hC : 10 ≤ P L (B \ I)) :
    ∃ w ∈ I, ∃ R ⊆ B \ I, R.card = 7 ∧ w ∉ R ∧ P L (insert w R) ≤ 4 := by
  have hCc : (B \ I).card = 8 := by rw [Finset.card_sdiff_of_subset hIB]; omega
  have hPB : P L B = P L (B \ I) + 2 * cr L (B \ I) I := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hIB]
    rw [P_union Finset.disjoint_sdiff, P_of_indep hI, cr_symm]; ring
  have hsum : (hiI L B I).card + (loI L B I).card = (B \ I).card :=
    Finset.card_filter_add_card_filter_not _
  have hLo := card_loI_le hT h9 hIB hI hIc
  have hCsplit : B \ I = hiI L B I ∪ loI L B I := by
    rw [hiI, loI, Finset.filter_union_filter_not_eq]
  have hdisj : Disjoint (hiI L B I) (loI L B I) := by
    rw [hiI, loI]; exact Finset.disjoint_filter_filter_not _ _ _
  have hHind := hiI_indep hT hIB hIc
  have hHC : hiI L B I ⊆ B \ I := Finset.filter_subset _ _
  have hHB : hiI L B I ⊆ B := hHC.trans Finset.sdiff_subset
  have hHI : ∀ r ∈ hiI L B I, dg L r I ≤ 7 := fun r _ => by rw [← hIc]; exact dg_le_card _ _
  rcases (show (loI L B I).card = 0 ∨ (loI L B I).card = 1 ∨ (loI L B I).card = 2 by omega)
    with h0 | h1 | h2
  · -- no low vertex: `C` is independent
    exfalso
    rw [Finset.card_eq_zero] at h0
    rw [hCsplit, h0, Finset.union_empty, P_of_indep hHind] at hC
    omega
  · -- one low vertex
    obtain ⟨x, hxL⟩ := Finset.card_eq_one.mp h1
    have hxL' : x ∈ loI L B I := by rw [hxL]; simp
    have hxC : x ∈ B \ I := (Finset.mem_filter.mp hxL').1
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hxC).1
    have hHc : (hiI L B I).card = 7 := by omega
    have hq1 := one_le_dg_I hα hIB hI hIc hxC
    generalize hs : dg L x (hiI L B I) = s
    generalize hq : dg L x I = q at hq1
    have hPC : P L (B \ I) = 2 * s := by
      rw [hCsplit, hxL, P_union (by rw [← hxL]; exact hdisj), P_of_indep hHind, P_singleton,
        cr_symm, cr_singleton_left, hs]; ring
    have hcr : cr L (B \ I) I = ∑ r ∈ hiI L B I, dg L r I + q := by
      rw [hCsplit, hxL, cr_union_left (by rw [← hxL]; exact hdisj), cr_singleton_left, hq]
      rfl
    have hhigh : ∀ r ∈ hiI L B I, dg L r I + q * (if L.Adj x r then 1 else 0) ≤ 7 := by
      intro r hr
      by_cases hxr : L.Adj x r
      · have := dg_add_le_of_adj_on hT hIB hxB (hHB hr) hxr
        rw [if_pos hxr]; omega
      · rw [if_neg hxr]; have := hHI r hr; omega
    have hHsum : ∑ r ∈ hiI L B I, dg L r I + q * s ≤ 49 := by
      have := Finset.sum_le_sum hhigh
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
      simp only [Finset.sum_const, hHc, smul_eq_mul] at this
      rw [← hs]; exact this
    have hs5 : 5 ≤ s := by omega
    have hq1' : q = 1 := by
      by_contra hne
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 5 := ⟨s - 5, by omega⟩
      rw [hPB, hPC, hcr] at hP
      nlinarith [Nat.zero_le (q' * s')]
    -- the single neighbour `w` of `x` in `I`
    have hcardf : (I.filter (L.Adj x)).card = 1 := by rw [← dg_eq_card, hq, hq1']
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcardf
    have hwf : w ∈ I.filter (L.Adj x) := by rw [hw]; simp
    rw [Finset.mem_filter] at hwf
    have hwB : w ∈ B := hIB hwf.1
    have hwH : w ∉ hiI L B I := fun h => (Finset.mem_sdiff.mp (hHC h)).2 hwf.1
    have hdisj2 := dg_add_le_of_adj_on hT hHB hxB hwB hwf.2
    refine ⟨w, hwf.1, hiI L B I, hHC, hHc, hwH, ?_⟩
    rw [P_insert hwH, P_of_indep hHind]
    omega
  · -- two adjacent low vertices with three neighbours each in `I`
    exfalso
    obtain ⟨x, y, hxy, hxyL⟩ := Finset.card_eq_two.mp h2
    have hxL : x ∈ loI L B I := by rw [hxyL]; simp
    have hyL : y ∈ loI L B I := by rw [hxyL]; simp
    obtain ⟨hadj, hpx, hpy⟩ := loI_pair hT h9 hIB hI hIc hxL hyL hxy
    have hxB : x ∈ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxL).1).1
    have hyB : y ∈ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyL).1).1
    have hHc : (hiI L B I).card = 6 := by omega
    generalize hs : dg L x (hiI L B I) + dg L y (hiI L B I) = s
    have hPC : P L (B \ I) = 2 + 2 * s := by
      rw [hCsplit, P_union hdisj, P_of_indep hHind, hxyL, cr_symm]
      have hPxy : P L ({x, y} : Finset V) = 2 := by
        rw [show ({x, y} : Finset V) = insert x {y} from rfl, P_insert (by simpa using hxy),
          P_singleton, dg_singleton, if_pos hadj]
      have hcr : cr L ({x, y} : Finset V) (hiI L B I) = s := by
        unfold cr; rw [Finset.sum_pair hxy, hs]
      rw [hPxy, hcr]
    have hhigh : ∀ r ∈ hiI L B I, dg L r I + 3 * ((if L.Adj x r then 1 else 0) +
        (if L.Adj y r then 1 else 0)) ≤ 7 := by
      intro r hr
      have hrB := hHB hr
      have hpr := hHI r hr
      by_cases hxr : L.Adj x r
      · have hyr : ¬ L.Adj y r := fun hyr => hT x hxB y hyB r hrB hadj hyr hxr
        have := dg_add_le_of_adj_on hT hIB hxB hrB hxr
        rw [if_pos hxr, if_neg hyr]; omega
      · by_cases hyr : L.Adj y r
        · have := dg_add_le_of_adj_on hT hIB hyB hrB hyr
          rw [if_neg hxr, if_pos hyr]; omega
        · rw [if_neg hxr, if_neg hyr]; omega
    have hHsum : ∑ r ∈ hiI L B I, dg L r I + 3 * s ≤ 42 := by
      have := Finset.sum_le_sum hhigh
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at this
      simp only [Finset.sum_const, hHc, smul_eq_mul] at this
      have e : ∑ r ∈ hiI L B I, (if L.Adj x r then 1 else 0) +
          ∑ r ∈ hiI L B I, (if L.Adj y r then 1 else 0) = s := hs
      omega
    have hcr : cr L (B \ I) I = 6 + ∑ r ∈ hiI L B I, dg L r I := by
      rw [hCsplit, cr_union_left hdisj, hxyL]
      unfold cr
      rw [Finset.sum_pair hxy, hpx, hpy]; ring
    rw [hPB, hPC, hcr] at hP
    omega

end cover

end Erdos617.R8

-- ===== R9/Defs.lean =====

/-!
# Erdős Problem 617, r = 9: basic definitions

Ten-set caps, nine-cliques and the minimum-degree accounting for nine colours. Edge counts are
doubled. The colour-independent lemmas (complements, averaging, plain accounting) come from the
r = 8 development.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R9

open Erdos617
open Erdos617.R8 (dg_add_dg_compl P_add_P_compl indep_compl_iff clq_compl_iff
  exists_subset_avg_ge accounting0)

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Every ten vertices of `W` span at most 37 edges. -/
def Cap10 (W : Finset V) : Prop := ∀ S ⊆ W, S.card = 10 → P G S ≤ 74

variable (G) in
/-- `W` contains a clique on nine vertices. -/
def HasK9 (W : Finset V) : Prop := ∃ B ⊆ W, B.card = 9 ∧ Clq G B

lemma Cap10.mono {W W' : Finset V} (h : Cap10 G W) (hW : W' ⊆ W) : Cap10 G W' :=
  fun S hS hc => h S (hS.trans hW) hc

lemma HasK9.mono {W W' : Finset V} (h : HasK9 G W') (hW : W' ⊆ W) : HasK9 G W := by
  obtain ⟨B, hB, hc, hq⟩ := h; exact ⟨B, hB.trans hW, hc, hq⟩

/-- A vertex outside a nine-clique has at most one neighbour in it. -/
lemma Cap10.dg_clq9_le_one {W B : Finset V} (hA : Cap10 G W) (hBW : B ⊆ W) (hB : B.card = 9)
    (hq : Clq G B) {x : V} (hx : x ∈ W) (hxB : x ∉ B) : dg G x B ≤ 1 := by
  have h10 : (insert x B).card = 10 := by rw [Finset.card_insert_of_notMem hxB, hB]
  have := hA _ (Finset.insert_subset hx hBW) h10
  rw [P_insert hxB, P_of_clq hq, hB] at this
  omega

/-- A ten-vertex clique violates the cap. -/
lemma Cap10.not_clq10 {W S : Finset V} (hA : Cap10 G W) (hS : S ⊆ W) (hc : 10 ≤ S.card) :
    ¬ Clq G S := by
  intro hq
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := 10) hc
  have := hA T (hTS.trans hS) hTc
  rw [P_of_clq (hq.mono hTS), hTc] at this
  omega

/-- Removing a nine-clique lowers the independence number. -/
lemma peel9_alpha {W B : Finset V} {s : ℕ} (hA : Cap10 G W) (hα : AlphaLe G W (s + 1))
    (hs : s ≤ 7) (hBW : B ⊆ W) (hB : B.card = 9) (hq : Clq G B) : AlphaLe G (W \ B) s := by
  intro I hI hInd
  have hIW : I ⊆ W := hI.trans Finset.sdiff_subset
  have hIc : I.card ≤ s + 1 := hα I hIW hInd
  set T := I.biUnion (fun x => B.filter (G.Adj x)) with hT
  have hTc : T.card ≤ I.card := by
    calc T.card ≤ ∑ x ∈ I, (B.filter (G.Adj x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ I, 1 := Finset.sum_le_sum (fun x hx => by
          rw [← dg_eq_card]
          exact hA.dg_clq9_le_one hBW hB hq (hIW hx) (Finset.mem_sdiff.mp (hI hx)).2)
      _ = I.card := by simp
  obtain ⟨b, hbB, hbT⟩ : ∃ b ∈ B, b ∉ T := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (show B ⊆ T from hcon)
    omega
  have hbI : b ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 hbB
  have hInd' : Indep G (insert b I) := by
    refine indep_insert hInd (fun x hx hadj => hbT ?_)
    rw [hT, Finset.mem_biUnion]
    exact ⟨x, hx, Finset.mem_filter.mpr ⟨hbB, hadj.symm⟩⟩
  have := hα _ (Finset.insert_subset (hBW hbB) hIW) hInd'
  rw [Finset.card_insert_of_notMem hbI] at this
  omega

lemma peel9_P {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 9) (hq : Clq G B) :
    P G (W \ B) + 72 ≤ P G W := by
  have := P_union (G := G) (Finset.disjoint_sdiff : Disjoint B (W \ B))
  rw [Finset.union_sdiff_of_subset hBW, P_of_clq hq, hB] at this
  omega

lemma peel9_card {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 9) :
    (W \ B).card + 9 = W.card := by
  have := Finset.card_sdiff_add_card_eq_card hBW
  omega

/-! ### Minimum-degree accounting -/

/-- The doubled upper bound on the edges inside the neighbourhood of a minimum-degree vertex. -/
def pnMax9 (d : ℕ) : ℕ := if d < 8 then d * (d - 1) else if d = 8 then 54 else 7 * d * (d - 1) / 9

/-- The doubled gain from deleting a closed neighbourhood of a minimum-degree vertex. -/
def gain9 (d : ℕ) : ℕ := 2 * (d * d) - pnMax9 d

lemma pn_le_pnMax9 {v : V} {W : Finset V} (hv : v ∈ W) (hA : Cap10 G W) (hK : ¬ HasK9 G W) :
    P G (nb G v W) ≤ pnMax9 (dg G v W) := by
  set d := dg G v W with hd
  have hNc : (nb G v W).card = d := card_nb v W
  have hle := P_le (G := G) (nb G v W)
  rw [hNc] at hle
  unfold pnMax9
  split_ifs with h7 h7'
  · exact hle
  · -- `N` is not a clique, else `N ∪ {v}` is a nine-clique
    by_contra hgt
    push Not at hgt
    have hev := P_even (G := G) (nb G v W)
    rw [h7'] at hle hNc
    have hq : Clq G (nb G v W) := clq_of_P (by rw [hNc]; obtain ⟨k, hk⟩ := hev; omega)
    have hvN := v_not_mem_nb (G := G) v W
    have hq' : Clq G (insert v (nb G v W)) :=
      clq_insert hq (fun x hx _ => (mem_nb.mp hx).2)
    exact hK ⟨insert v (nb G v W), Finset.insert_subset hv (nb_subset v W),
      by rw [Finset.card_insert_of_notMem hvN, hNc], hq'⟩
  · -- average the cap over nine-subsets of `N`
    have h9 : 9 ≤ (nb G v W).card := by omega
    obtain ⟨S, hSN, hSc, hS⟩ := exists_subset_avg_ge (G := G) (nb G v W) 9 h9
    have hvS : v ∉ S := fun h => v_not_mem_nb v W (hSN h)
    have h10 : (insert v S).card = 10 := by rw [Finset.card_insert_of_notMem hvS, hSc]
    have hcap := hA _ (Finset.insert_subset hv ((hSN.trans (nb_subset v W)))) h10
    rw [P_insert hvS] at hcap
    have hdvS : dg G v S = 9 := by
      rw [dg_eq_card_of_clq (fun x hx => (mem_nb.mp (hSN hx)).2), hSc]
    rw [hdvS] at hcap
    rw [hNc] at hS
    have hPS : P G S ≤ 56 := by omega
    have h16 : 16 * (d * (d - 1)) ≤ (d * (d - 1) - P G (nb G v W)) * 72 := by
      have : 16 ≤ 9 * (9 - 1) - P G S := by omega
      calc 16 * (d * (d - 1)) ≤ (9 * (9 - 1) - P G S) * (d * (d - 1)) :=
            Nat.mul_le_mul_right _ this
        _ ≤ _ := hS
    have h4 : P G (nb G v W) * 9 ≤ 7 * (d * (d - 1)) := by
      generalize d * (d - 1) = X at *
      generalize P G (nb G v W) = pN at *
      omega
    have e3 : 7 * d * (d - 1) = 7 * (d * (d - 1)) := by ring
    rw [e3]
    omega

/-- The accounting step: `P(nn) + gain9 d ≤ P W` for a minimum-degree vertex. -/
lemma accounting9 {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W)
    (hA : Cap10 G W) (hK : ¬ HasK9 G W) :
    P G (nn G v W) + gain9 (dg G v W) ≤ P G W := by
  have h1 := mindeg_sum (G := G) hv hmin
  have h2 := pn_le_pnMax9 (G := G) hv hA hK
  have h3 := P_le (G := G) (nb G v W)
  rw [card_nb] at h3
  rw [P_split (G := G) hv]
  unfold gain9
  generalize dg G v W = d at *
  generalize P G (nb G v W) = pN at *
  omega

end Erdos617.R9

-- ===== R9/Table.lean =====

/-!
# Erdős Problem 617, r = 9: recursive edge floors

A floor table is a list indexed by the number of vertices `m`: `none` says that no vertex set of
the family has `m` vertices, `some b` says that every such set spans at least `b` doubled edges.
`step_sound` proves one row from the previous one by deleting the closed neighbourhood of a
minimum-degree vertex; the concrete rows are checked by `decide`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R9

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The claim an entry makes about a doubled edge count. -/
def Ok : Option ℕ → ℕ → Prop
  | none, _ => False
  | some b, p => b ≤ p

variable (G) in
/-- A table holds for a family of vertex sets. -/
def Holds (Fam : Finset V → Prop) (t : List (Option ℕ)) : Prop :=
  ∀ W, Fam W → Ok (t.getD W.card (some 0)) (P G W)

/-- The minimum of a list, `none` for the empty list. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | x :: xs => some (match minOpt xs with
      | none => x
      | some y => min x y)

lemma minOpt_le {l : List ℕ} {x : ℕ} (hx : x ∈ l) : ∃ y, minOpt l = some y ∧ y ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨_, rfl, ?_⟩
      cases minOpt l <;> simp
    · obtain ⟨y, hy, hyx⟩ := ih hx
      refine ⟨_, rfl, ?_⟩
      rw [hy]; simp; omega

/-- The value of the deletion step at `m` vertices. -/
def stepVal (g : ℕ → ℕ) (prev : List (Option ℕ)) (m : ℕ) : Option ℕ :=
  if m = 0 then some 0 else
    minOpt ((List.range m).filterMap (fun d =>
      (prev.getD (m - 1 - d) (some 0)).map (fun b => max (b + g d) (m * d + m * d % 2))))

/-- The entry-wise check of a row against the previous row. -/
def rowCheck (g : ℕ → ℕ) (prev cur : List (Option ℕ)) (emptyAt : ℕ → Bool) : Bool :=
  decide (cur.length ≤ 83) && (List.range 83).all fun m =>
    match cur.getD m (some 0) with
    | none => emptyAt m || (stepVal g prev m).isNone
    | some c => match stepVal g prev m with
      | none => true
      | some v => decide (c ≤ v)

lemma ok_mono {o : Option ℕ} {p q : ℕ} (h : Ok o p) (hpq : p ≤ q) : Ok o q := by
  cases o with
  | none => exact h
  | some b => exact le_trans h hpq

/-- The value of the step bounds `P W` from below. -/
lemma stepVal_bound {g : ℕ → ℕ} {prev : List (Option ℕ)} (FamP FamC : Finset V → Prop)
    (hprev : Holds G FamP prev)
    (hnn : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) → FamP (nn G x W))
    (hacc : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) →
      P G (nn G x W) + g (dg G x W) ≤ P G W)
    {W : Finset V} (hW : FamC W) :
    ∃ v, stepVal g prev W.card = some v ∧ v ≤ P G W := by
  by_cases h0 : W.card = 0
  · exact ⟨0, by simp [stepVal, h0], Nat.zero_le _⟩
  have hne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hmin⟩ := exists_mindeg (G := G) hne
  have hsplit := card_split (G := G) hx
  have hU := hprev _ (hnn W hW x hx hmin)
  have hUc : (nn G x W).card = W.card - 1 - dg G x W := by omega
  rw [hUc] at hU
  have hacc' := hacc W hW x hx hmin
  have hmd := mindeg_le (G := G) hx hmin
  have hev := P_even (G := G) W
  cases hb : prev.getD (W.card - 1 - dg G x W) (some 0) with
  | none => rw [hb] at hU; exact hU.elim
  | some b =>
    rw [hb] at hU
    have hU' : b ≤ P G (nn G x W) := hU
    set m := W.card
    set d := dg G x W
    have hmem : max (b + g d) (m * d + m * d % 2) ∈ (List.range m).filterMap (fun d =>
        (prev.getD (m - 1 - d) (some 0)).map (fun b => max (b + g d) (m * d + m * d % 2))) := by
      rw [List.mem_filterMap]
      exact ⟨d, List.mem_range.mpr (by omega), by rw [hb]; rfl⟩
    obtain ⟨y, hy, hyle⟩ := minOpt_le hmem
    refine ⟨y, by unfold stepVal; rw [if_neg h0]; exact hy, le_trans hyle ?_⟩
    have h2 : m * d + m * d % 2 ≤ P G W := by
      obtain ⟨k, hk⟩ := hev
      omega
    exact max_le (by omega) h2

/-- Soundness of a checked row. -/
theorem step_sound {g : ℕ → ℕ} {prev cur : List (Option ℕ)} {emptyAt : ℕ → Bool}
    (FamP FamC : Finset V → Prop) (hcheck : rowCheck g prev cur emptyAt = true)
    (hprev : Holds G FamP prev)
    (hnn : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) → FamP (nn G x W))
    (hacc : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) →
      P G (nn G x W) + g (dg G x W) ≤ P G W)
    (hempty : ∀ W, FamC W → emptyAt W.card = true → False) :
    Holds G FamC cur := by
  intro W hW
  unfold rowCheck at hcheck
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨hlen, hcheck⟩ := hcheck
  obtain ⟨v, hv, hvP⟩ := stepVal_bound FamP FamC hprev hnn hacc hW
  by_cases hm : W.card < 83
  · have hc := List.all_eq_true.mp hcheck W.card (List.mem_range.mpr hm)
    cases hcur : cur.getD W.card (some 0) with
    | none =>
      rw [hcur] at hc
      simp only [Bool.or_eq_true] at hc
      rcases hc with he | hn
      · exact (hempty W hW he).elim
      · rw [hv] at hn; simp at hn
    | some c =>
      rw [hcur, hv] at hc
      simp only [decide_eq_true_eq] at hc
      exact le_trans hc hvP
  · have : cur.getD W.card (some 0) = some 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [this]; exact Nat.zero_le _

def row0 : List (Option ℕ) := [some 0, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row1 : List (Option ℕ) := [some 0, some 0, some 2, some 6, some 12, some 20, some 30, some 42, some 56, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row2 : List (Option ℕ) := [some 0, some 0, some 0, some 2, some 4, some 8, some 12, some 18, some 24, some 32, some 40, some 50, some 60, some 72, some 84, some 98, some 112, some 136, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row3 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 10, some 14, some 18, some 24, some 30, some 36, some 44, some 52, some 60, some 70, some 80, some 90, some 102, some 114, some 126, some 140, some 154, some 168, some 192, some 242, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row4 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 12, some 16, some 20, some 24, some 30, some 36, some 42, some 48, some 56, some 64, some 72, some 80, some 90, some 100, some 110, some 120, some 132, some 144, some 156, some 168, some 182, some 196, some 210, some 224, some 248, some 272, some 316, some 348, some 384, some 418, some 468, some 520, some 574, some 630, some 688, some 748, some 810, some 874, some 940, some 1008, some 1078, some 1150, some 1224, some 1300, some 1378, some 1458, some 1540, some 1624, some 1710, some 1798, some 1888, some 1980, some 2074, some 2170, some 2268, some 2368, some 2470, some 2574, some 2680, some 2788, some 2898, some 3010, some 3124, some 3240, some 3358, some 3478, some 3600, some 3724, some 3850, some 3978, some 4108, some 4240, some 4374, some 4510]

def row5 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 14, some 18, some 22, some 26, some 30, some 36, some 42, some 48, some 54, some 60, some 68, some 76, some 84, some 92, some 100, some 110, some 120, some 130, some 140, some 150, some 162, some 174, some 186, some 198, some 210, some 224, some 238, some 252, some 266, some 280, some 304, some 328, some 346, some 390, some 422, some 454, some 478, some 514, some 541, some 575, some 612, some 654, some 690, some 737, some 771, some 825, some 861, some 917, some 956, some 1014, some 1055, some 1115, some 1158, some 1216, some 1266, some 1320, some 1379, some 1430, some 1496, some 1549, some 1617, some 1673, some 1743, some 1801, some 1873, some 1934, some 2002, some 2071, some 2136, some 2212, some 2280, some 2358]

def row6 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 16, some 20, some 24, some 28, some 32, some 36, some 42, some 48, some 54, some 60, some 66, some 72, some 80, some 88, some 96, some 104, some 112, some 120, some 130, some 140, some 150, some 160, some 170, some 180, some 192, some 204, some 216, some 228, some 240, some 252, some 266, some 280, some 294, some 308, some 322, some 336, some 360, some 384, some 402, some 420, some 464, some 496, some 528, some 552, some 584, some 608, some 644, some 671, some 698, some 732, some 761, some 798, some 840, some 871, some 907, some 952, some 988, some 1022, some 1066, some 1112, some 1148, some 1187, some 1243, some 1282, some 1323, some 1381, some 1422, some 1465, some 1525, some 1568]

def row7 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 14, some 18, some 22, some 26, some 30, some 34, some 38, some 42, some 48, some 54, some 60, some 66, some 72, some 78, some 84, some 92, some 100, some 108, some 116, some 124, some 132, some 140, some 150, some 160, some 170, some 180, some 190, some 200, some 210, some 222, some 234, some 246, some 258, some 270, some 282, some 294, some 308, some 322, some 336, some 350, some 364, some 378, some 392, some 416, some 440, some 458, some 476, some 494, some 538, some 570, some 602, some 626, some 658, some 682, some 714, some 738, some 770, some 801, some 828, some 855, some 888, some 918, some 947, some 984, some 1015, some 1057, some 1088, some 1124, some 1158]

def row8 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 14, some 16, some 20, some 24, some 28, some 32, some 36, some 40, some 44, some 48, some 54, some 60, some 66, some 72, some 78, some 84, some 90, some 96, some 104, some 112, some 120, some 128, some 136, some 144, some 152, some 160, some 170, some 180, some 190, some 200, some 210, some 220, some 230, some 240, some 252, some 264, some 276, some 288, some 300, some 312, some 324, some 336, some 350, some 364, some 378, some 392, some 406, some 420, some 434, some 448, some 472, some 496, some 514, some 532, some 550, some 568, some 612, some 644, some 676, some 700, some 732, some 756, some 788, some 812, some 844, some 868, some 895, some 927]

def row3gen : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 10, some 14, some 18, some 24, some 30, some 36, some 44, some 52, some 60, some 70, some 80, some 90, some 102, some 114, some 126, some 140, some 154, some 168, some 192, some 210, some 244, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row4gen : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 12, some 16, some 20, some 24, some 30, some 36, some 42, some 48, some 56, some 64, some 72, some 80, some 90, some 100, some 110, some 120, some 132, some 144, some 156, some 168, some 182, some 196, some 210, some 224, some 248, some 272, some 316, some 348, some 372, some 418, some 468, some 520, some 574, some 630, some 688, some 748, some 810, some 874, some 940, some 1008, some 1078, some 1150, some 1224, some 1300, some 1378, some 1458, some 1540, some 1624, some 1710, some 1798, some 1888, some 1980, some 2074, some 2170, some 2268, some 2368, some 2470, some 2574, some 2680, some 2788, some 2898, some 3010, some 3124, some 3240, some 3358, some 3478, some 3600, some 3724, some 3850, some 3978, some 4108, some 4240, some 4374, some 4510]

def trow1 : List (Option ℕ) := [some 0, some 0, some 2, some 6, some 12, some 20, some 30, some 42, some 56, some 72, some 90, some 110, some 132, some 156, some 182, some 210, some 240, some 272, some 306, some 342, some 380, some 420, some 462, some 506, some 552, some 600, some 650, some 702, some 756, some 812, some 870, some 930, some 992, some 1056, some 1122, some 1190, some 1260, some 1332, some 1406, some 1482, some 1560, some 1640, some 1722, some 1806, some 1892, some 1980, some 2070, some 2162, some 2256, some 2352, some 2450, some 2550, some 2652, some 2756, some 2862, some 2970, some 3080, some 3192, some 3306, some 3422, some 3540, some 3660, some 3782, some 3906, some 4032, some 4160, some 4290, some 4422, some 4556, some 4692, some 4830, some 4970, some 5112, some 5256, some 5402, some 5550, some 5700, some 5852, some 6006, some 6162, some 6320, some 6480, some 6642]

def trow2 : List (Option ℕ) := [some 0, some 0, some 0, some 2, some 4, some 8, some 12, some 18, some 24, some 32, some 40, some 50, some 60, some 72, some 84, some 98, some 112, some 128, some 144, some 162, some 180, some 200, some 220, some 242, some 264, some 288, some 312, some 338, some 364, some 392, some 420, some 450, some 480, some 512, some 544, some 578, some 612, some 648, some 684, some 722, some 760, some 800, some 840, some 882, some 924, some 968, some 1012, some 1058, some 1104, some 1152, some 1200, some 1250, some 1300, some 1352, some 1404, some 1458, some 1512, some 1568, some 1624, some 1682, some 1740, some 1800, some 1860, some 1922, some 1984, some 2048, some 2112, some 2178, some 2244, some 2312, some 2380, some 2450, some 2520, some 2592, some 2664, some 2738, some 2812, some 2888, some 2964, some 3042, some 3120, some 3200, some 3280]

def trow3 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 10, some 14, some 18, some 24, some 30, some 36, some 44, some 52, some 60, some 70, some 80, some 90, some 102, some 114, some 126, some 140, some 154, some 168, some 184, some 200, some 216, some 234, some 252, some 270, some 290, some 310, some 330, some 352, some 374, some 396, some 420, some 444, some 468, some 494, some 520, some 546, some 574, some 602, some 630, some 660, some 690, some 720, some 752, some 784, some 816, some 850, some 884, some 918, some 954, some 990, some 1026, some 1064, some 1102, some 1140, some 1180, some 1220, some 1260, some 1302, some 1344, some 1386, some 1430, some 1474, some 1518, some 1564, some 1610, some 1656, some 1704, some 1752, some 1800, some 1850, some 1900, some 1950, some 2002, some 2054, some 2106, some 2160]

def trow4 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 12, some 16, some 20, some 24, some 30, some 36, some 42, some 48, some 56, some 64, some 72, some 80, some 90, some 100, some 110, some 120, some 132, some 144, some 156, some 168, some 182, some 196, some 210, some 224, some 240, some 256, some 272, some 288, some 306, some 324, some 342, some 360, some 380, some 400, some 420, some 440, some 462, some 484, some 506, some 528, some 552, some 576, some 600, some 624, some 650, some 676, some 702, some 728, some 756, some 784, some 812, some 840, some 870, some 900, some 930, some 960, some 992, some 1024, some 1056, some 1088, some 1122, some 1156, some 1190, some 1224, some 1260, some 1296, some 1332, some 1368, some 1406, some 1444, some 1482, some 1520, some 1560, some 1600]

def trow5 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 14, some 18, some 22, some 26, some 30, some 36, some 42, some 48, some 54, some 60, some 68, some 76, some 84, some 92, some 100, some 110, some 120, some 130, some 140, some 150, some 162, some 174, some 186, some 198, some 210, some 224, some 238, some 252, some 266, some 280, some 296, some 312, some 328, some 344, some 360, some 378, some 396, some 414, some 432, some 450, some 470, some 490, some 510, some 530, some 550, some 572, some 594, some 616, some 638, some 660, some 684, some 708, some 732, some 756, some 780, some 806, some 832, some 858, some 884, some 910, some 938, some 966, some 994, some 1022, some 1050, some 1080, some 1110, some 1140, some 1170, some 1200, some 1232, some 1264]

def trow6 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 16, some 20, some 24, some 28, some 32, some 36, some 42, some 48, some 54, some 60, some 66, some 72, some 80, some 88, some 96, some 104, some 112, some 120, some 130, some 140, some 150, some 160, some 170, some 180, some 192, some 204, some 216, some 228, some 240, some 252, some 266, some 280, some 294, some 308, some 322, some 336, some 352, some 368, some 384, some 400, some 416, some 432, some 450, some 468, some 486, some 504, some 522, some 540, some 560, some 580, some 600, some 620, some 640, some 660, some 682, some 704, some 726, some 748, some 770, some 792, some 816, some 840, some 864, some 888, some 912, some 936, some 962, some 988, some 1014, some 1040]

def trow7 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 14, some 18, some 22, some 26, some 30, some 34, some 38, some 42, some 48, some 54, some 60, some 66, some 72, some 78, some 84, some 92, some 100, some 108, some 116, some 124, some 132, some 140, some 150, some 160, some 170, some 180, some 190, some 200, some 210, some 222, some 234, some 246, some 258, some 270, some 282, some 294, some 308, some 322, some 336, some 350, some 364, some 378, some 392, some 408, some 424, some 440, some 456, some 472, some 488, some 504, some 522, some 540, some 558, some 576, some 594, some 612, some 630, some 650, some 670, some 690, some 710, some 730, some 750, some 770, some 792, some 814, some 836, some 858, some 880]

def trow8 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 14, some 16, some 20, some 24, some 28, some 32, some 36, some 40, some 44, some 48, some 54, some 60, some 66, some 72, some 78, some 84, some 90, some 96, some 104, some 112, some 120, some 128, some 136, some 144, some 152, some 160, some 170, some 180, some 190, some 200, some 210, some 220, some 230, some 240, some 252, some 264, some 276, some 288, some 300, some 312, some 324, some 336, some 350, some 364, some 378, some 392, some 406, some 420, some 434, some 448, some 464, some 480, some 496, some 512, some 528, some 544, some 560, some 576, some 594, some 612, some 630, some 648, some 666, some 684, some 702, some 720, some 740, some 760]

def trow9 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 14, some 16, some 18, some 22, some 26, some 30, some 34, some 38, some 42, some 46, some 50, some 54, some 60, some 66, some 72, some 78, some 84, some 90, some 96, some 102, some 108, some 116, some 124, some 132, some 140, some 148, some 156, some 164, some 172, some 180, some 190, some 200, some 210, some 220, some 230, some 240, some 250, some 260, some 270, some 282, some 294, some 306, some 318, some 330, some 342, some 354, some 366, some 378, some 392, some 406, some 420, some 434, some 448, some 462, some 476, some 490, some 504, some 520, some 536, some 552, some 568, some 584, some 600, some 616, some 632, some 648, some 666]


end Erdos617.R9

-- ===== R9/Floors.lean =====

/-!
# Erdős Problem 617, r = 9: the edge floors

The family `Fam a`: vertex sets of the target colour with the ten-set cap, the colour density,
independence number at most `a` and no nine-clique. Given the ladder (`E2`, `E3`), the floor on
26 vertices (`F26`), the emptiness on 27 vertices (`F27`) and the bridge on 37 vertices (`F37`),
the rows of `Table.lean` hold for these families.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Erdos617.R9

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The Turán floor for independence number nine, doubled. -/
def t9 (n : ℕ) : ℕ := (trow9.getD n (some 0)).getD 0

variable (G) in
/-- Colour density: the other eight colours each span at least `t9 |S| / 2` edges in `S`. -/
def Dens (W : Finset V) : Prop := ∀ S ⊆ W, P G S + 8 * t9 S.card ≤ S.card * (S.card - 1)

lemma Dens.mono {W W' : Finset V} (h : Dens G W) (hW : W' ⊆ W) : Dens G W' :=
  fun S hS => h S (hS.trans hW)

variable (G) in
/-- The family of the recursion. -/
def Fam (a : ℕ) (W : Finset V) : Prop :=
  Cap10 G W ∧ Dens G W ∧ AlphaLe G W a ∧ ¬ HasK9 G W

lemma Fam.mono {a : ℕ} {W W' : Finset V} (h : Fam G a W) (hW : W' ⊆ W) : Fam G a W' :=
  ⟨h.1.mono hW, h.2.1.mono hW, h.2.2.1.mono hW, fun hK => h.2.2.2 (hK.mono hW)⟩

lemma getD_of_length_le {l : List (Option ℕ)} {m : ℕ} (h : l.length ≤ m) :
    l.getD m (some 0) = some 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

lemma fam_nn {a : ℕ} {W : Finset V} (hW : Fam G (a + 1) W) {x : V} (hx : x ∈ W) :
    Fam G a (nn G x W) :=
  ⟨hW.1.mono (nn_subset x W), hW.2.1.mono (nn_subset x W), alpha_nn hx hW.2.2.1,
    fun h => hW.2.2.2 (h.mono (nn_subset x W))⟩

lemma fam_acc {a : ℕ} {W : Finset V} (hW : Fam G a W) {x : V} (hx : x ∈ W)
    (hmin : ∀ y ∈ W, dg G x W ≤ dg G y W) : P G (nn G x W) + gain9 (dg G x W) ≤ P G W :=
  accounting9 hx hmin hW.1 hW.2.2.2

lemma clq_of_alpha1 {W : Finset V} (h : AlphaLe G W 1) : Clq G W := by
  intro x hx y hy hxy
  by_contra hn
  have hI : Indep G {x, y} := by
    intro u hu w hw huw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd rfl huw
    · exact hn
    · exact fun h => hn h.symm
    · exact absurd rfl huw
  have := h {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) hI
  rw [Finset.card_pair hxy] at this; omega

lemma holds_row1 : Holds G (Fam G 1) row1 := by
  intro W hW
  have hq : Clq G W := clq_of_alpha1 hW.2.2.1
  have hm : W.card ≤ 8 := by
    by_contra h
    obtain ⟨B, hBW, hBc⟩ := Finset.exists_subset_card_eq (s := W) (n := 9) (by omega)
    exact hW.2.2.2 ⟨B, hBW, hBc, hq.mono hBW⟩
  have hP := P_of_clq hq
  have key : ∀ m ≤ 8, row1.getD m (some 0) = some (m * (m - 1)) := by decide
  rw [key _ hm, hP]
  exact le_rfl

section floors

variable (E2 : ∀ W : Finset V, Fam G 2 W → 18 ≤ W.card → False)
  (E3 : ∀ W : Finset V, Fam G 3 W → 28 ≤ W.card → False)
  (F26 : ∀ W : Finset V, Fam G 3 W → W.card = 26 → 242 ≤ P G W)
  (F27 : ∀ W : Finset V, Fam G 3 W → W.card = 27 → False)
  (F37 : ∀ W : Finset V, Fam G 4 W → W.card = 37 → 384 ≤ P G W)

include E2 in
lemma holds_row2 : Holds G (Fam G 2) row2 :=
  step_sound (Fam G 1) (Fam G 2)
    (by decide : rowCheck gain9 row1 row2 (fun m => decide (18 ≤ m)) = true)
    holds_row1 (fun W hW x hx _ => fam_nn hW hx) (fun W hW x hx hmin => fam_acc hW hx hmin)
    (fun W hW he => E2 W hW (by simpa using he))

include E2 E3 in
lemma holds_row3gen : Holds G (Fam G 3) row3gen :=
  step_sound (Fam G 2) (Fam G 3)
    (by decide : rowCheck gain9 row2 row3gen (fun m => decide (28 ≤ m)) = true)
    (holds_row2 E2) (fun W hW x hx _ => fam_nn hW hx) (fun W hW x hx hmin => fam_acc hW hx hmin)
    (fun W hW he => E3 W hW (by simpa using he))

include E2 E3 F26 F27 in
lemma holds_row3 : Holds G (Fam G 3) row3 := by
  intro W hW
  have hg := holds_row3gen E2 E3 W hW
  have key : ∀ m < 83, m ≠ 26 → m ≠ 27 → row3.getD m (some 0) = row3gen.getD m (some 0) := by
    decide
  by_cases h26 : W.card = 26
  · have e : row3.getD 26 (some 0) = some 242 := by decide
    rw [h26, e]; exact F26 W hW h26
  by_cases h27 : W.card = 27
  · exact (F27 W hW h27).elim
  by_cases hm : W.card < 83
  · rw [key _ hm h26 h27]; exact hg
  · rw [getD_of_length_le (by simp [row3]; omega)]; exact Nat.zero_le _

include E2 E3 F26 F27 in
lemma holds_row4gen : Holds G (Fam G 4) row4gen :=
  step_sound (Fam G 3) (Fam G 4)
    (by decide : rowCheck gain9 row3 row4gen (fun _ => false) = true)
    (holds_row3 E2 E3 F26 F27) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 F26 F27 F37 in
lemma holds_row4 : Holds G (Fam G 4) row4 := by
  intro W hW
  have hg := holds_row4gen E2 E3 F26 F27 W hW
  have key : ∀ m < 83, m ≠ 37 → row4.getD m (some 0) = row4gen.getD m (some 0) := by
    decide
  by_cases h37 : W.card = 37
  · have e : row4.getD 37 (some 0) = some 384 := by decide
    rw [h37, e]; exact F37 W hW h37
  by_cases hm : W.card < 83
  · rw [key _ hm h37]; exact hg
  · rw [getD_of_length_le (by simp [row4]; omega)]; exact Nat.zero_le _

include E2 E3 F26 F27 F37 in
lemma holds_row5 : Holds G (Fam G 5) row5 :=
  step_sound (Fam G 4) (Fam G 5) (by decide : rowCheck gain9 row4 row5 (fun _ => false) = true)
    (holds_row4 E2 E3 F26 F27 F37) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 F26 F27 F37 in
lemma holds_row6 : Holds G (Fam G 6) row6 :=
  step_sound (Fam G 5) (Fam G 6) (by decide : rowCheck gain9 row5 row6 (fun _ => false) = true)
    (holds_row5 E2 E3 F26 F27 F37) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 F26 F27 F37 in
lemma holds_row7 : Holds G (Fam G 7) row7 :=
  step_sound (Fam G 6) (Fam G 7) (by decide : rowCheck gain9 row6 row7 (fun _ => false) = true)
    (holds_row6 E2 E3 F26 F27 F37) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 F26 F27 F37 in
lemma holds_row8 : Holds G (Fam G 8) row8 :=
  step_sound (Fam G 7) (Fam G 8) (by decide : rowCheck gain9 row7 row8 (fun _ => false) = true)
    (holds_row7 E2 E3 F26 F27 F37) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

end floors

end Erdos617.R9

-- ===== R9/Ladder.lean =====

/-!
# Erdős Problem 617, r = 9: the ladder

No set of the family has independence number at most two and 18 vertices, or independence
number at most three and 28 vertices. The first case is the equality case of the counting: the
complement is then 8-regular and triangle-free with independence number at most eight, which
`no_regular18` excludes by a short direct argument.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Erdos617.R9

open Erdos617
open Erdos617.R8 (TriFree dg_pos_of_adj' dg_add_le_of_adj_on dg_add_dg_compl P_add_P_compl
  indep_compl_iff clq_compl_iff)

variable {V : Type*} [DecidableEq V]

section regular

variable {L : SimpleGraph V} [DecidableRel L.Adj]

lemma nb_indep' {B : Finset V} (hT : TriFree L B) {z : V} (hz : z ∈ B) : Indep L (nb L z B) := by
  intro x hx y hy hxy hadj
  rw [mem_nb] at hx hy
  exact hT z hz x hx.1 y hy.1 hx.2 hadj hy.2

/-- **No 8-regular triangle-free graph on 18 vertices has independence number at most eight.**
Take an edge `xy` and let `X = N(y)`, `Y = N(x)`, two disjoint independent 8-sets, and `R` the
two other vertices. A vertex `u ∈ R` has a neighbour `a ∈ X` and a neighbour `b ∈ Y` (else `X`
or `Y` grows to an independent 9-set). The neighbours of `a` lie in `Y ∪ R` and avoid `N(u)`,
so `u` has at most two neighbours in `Y`; likewise at most two in `X`, so `deg u ≤ 5`. -/
theorem no_regular18 {B : Finset V} (hT : TriFree L B) (hα : AlphaLe L B 8) (hB : B.card = 18)
    (hreg : ∀ x ∈ B, dg L x B = 8) : False := by
  obtain ⟨x, hx⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
  have hxpos : 0 < (B.filter (L.Adj x)).card := by rw [← dg_eq_card, hreg x hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hxpos
  rw [Finset.mem_filter] at hy
  obtain ⟨hyB, hxy⟩ := hy
  set X := nb L y B with hXdef
  set Y := nb L x B with hYdef
  have hXB : X ⊆ B := nb_subset y B
  have hYB : Y ⊆ B := nb_subset x B
  have hXc : X.card = 8 := by rw [card_nb, hreg y hyB]
  have hYc : Y.card = 8 := by rw [card_nb, hreg x hx]
  have hXI : Indep L X := nb_indep' hT hyB
  have hYI : Indep L Y := nb_indep' hT hx
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro z hzX hzY
    rw [mem_nb] at hzX hzY
    exact hT x hx y hyB z hzX.1 hxy hzX.2 hzY.2
  have hUB : X ∪ Y ⊆ B := Finset.union_subset hXB hYB
  set R := B \ (X ∪ Y) with hRdef
  have hRc : R.card = 2 := by
    rw [hRdef, Finset.card_sdiff_of_subset hUB, Finset.card_union_of_disjoint hXY, hXc, hYc, hB]
  have hdec : ∀ v, dg L v B = dg L v X + dg L v Y + dg L v R := by
    intro v
    conv_lhs => rw [← Finset.union_sdiff_of_subset hUB]
    rw [dg_union Finset.disjoint_sdiff, dg_union hXY]
  obtain ⟨u, hu⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
  have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
  have huXY : u ∉ X ∪ Y := (Finset.mem_sdiff.mp hu).2
  rw [Finset.mem_union, not_or] at huXY
  -- `u` has a neighbour in each of `X` and `Y`
  have hgrow : ∀ Z : Finset V, Z ⊆ B → Z.card = 8 → Indep L Z → u ∉ Z → 1 ≤ dg L u Z := by
    intro Z hZB hZc hZI huZ
    by_contra h0
    have hI : Indep L (insert u Z) :=
      indep_insert hZI (fun w hw hadj => by have := dg_pos_of_adj' hw hadj; omega)
    have := hα _ (Finset.insert_subset huB hZB) hI
    rw [Finset.card_insert_of_notMem huZ, hZc] at this
    omega
  have hsX := hgrow X hXB hXc hXI huXY.1
  have hsY := hgrow Y hYB hYc hYI huXY.2
  -- a neighbour of `u` in one side bounds `u`'s degree into the other side
  have hRle : ∀ v, dg L v R ≤ 2 := fun v => by rw [← hRc]; exact dg_le_card _ _
  have hbound : ∀ Z Z' : Finset V, Z ⊆ B → Z' ⊆ B → Z'.card = 8 → Indep L Z →
      (∀ v, dg L v B = dg L v Z + dg L v Z' + dg L v R) → 1 ≤ dg L u Z → dg L u Z' ≤ 2 := by
    intro Z Z' hZB hZ'B hZ'c hZI hdecZ hpos
    rw [dg_eq_card] at hpos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at ha
    have haB := hZB ha.1
    have h1 := dg_add_le_of_adj_on hT hZ'B haB huB ha.2.symm
    have h2 : dg L a Z = 0 := dg_eq_zero_of (fun w hw hadj =>
      hZI a ha.1 w hw (fun h => by subst h; exact L.irrefl hadj) hadj)
    have h3 := hdecZ a
    have h4 := hreg a haB
    have h5 := hRle a
    omega
  have htY := hbound X Y hXB hYB hYc hXI hdec hsX
  have htX := hbound Y X hYB hXB hXc hYI (fun v => by rw [hdec v]; ring) hsY
  have huR : dg L u R ≤ 1 := by
    have h := dg_le_card_erase (G := L) hu
    rw [hRc] at h; exact h
  have := hdec u
  have := hreg u huB
  omega

end regular

variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Fam.exists_card {a : ℕ} {W : Finset V} (h : Fam G a W) {n : ℕ} (hn : n ≤ W.card) :
    ∃ W' ⊆ W, W'.card = n ∧ Fam G a W' := by
  obtain ⟨W', hW', hc⟩ := Finset.exists_subset_card_eq hn
  exact ⟨W', hW', hc, h.mono hW'⟩

/-- A lower bound on every degree gives a lower bound on `P`. -/
lemma P_ge_of_dg {W : Finset V} {d : ℕ} (h : ∀ x ∈ W, d ≤ dg G x W) : W.card * d ≤ P G W := by
  rw [P_eq_sum]
  calc W.card * d = ∑ _x ∈ W, d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum h

lemma t9_18 : t9 18 = 18 := by decide
lemma t9_28 : t9 28 = 60 := by decide

theorem empty2 (W : Finset V) (hW : Fam G 2 W) (hc : 18 ≤ W.card) : False := by
  obtain ⟨W, -, hc, hW⟩ := hW.exists_card hc
  obtain ⟨hA, hD, hα, hK⟩ := hW
  -- every vertex has at least nine neighbours
  have hdg : ∀ x ∈ W, 9 ≤ dg G x W := by
    intro x hx
    have hq := nn_clq hx hα
    have : (nn G x W).card ≤ 8 := by
      by_contra h
      obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := nn G x W) (n := 9) (by omega)
      exact hK ⟨B, hB.trans (nn_subset x W), hBc, hq.mono hB⟩
    have := card_split (G := G) hx
    omega
  have hP := P_ge_of_dg hdg
  have hDW := hD W subset_rfl
  rw [hc, t9_18] at hDW
  rw [hc] at hP
  -- so every degree is exactly nine
  have hdg9 : ∀ x ∈ W, dg G x W = 9 := by
    intro x hx
    by_contra hne
    have hlt : ∑ _y ∈ W, 9 < ∑ y ∈ W, dg G y W :=
      Finset.sum_lt_sum hdg ⟨x, hx, by have := hdg x hx; omega⟩
    rw [Finset.sum_const, smul_eq_mul, hc, ← P_eq_sum] at hlt
    omega
  -- the complement
  have hreg : ∀ x ∈ W, dg Gᶜ x W = 8 := by
    intro x hx
    have := dg_add_dg_compl (G := G) hx
    rw [hdg9 x hx, hc] at this; omega
  have hT : TriFree Gᶜ W := by
    intro x hx y hy w hw hxy hyw hxw
    have hI : Indep G {x, y, w} := by
      rw [← clq_compl_iff]
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | assumption | exact SimpleGraph.Adj.symm ‹_›
    have hne1 : x ≠ y := Gᶜ.ne_of_adj hxy
    have hne2 : y ≠ w := Gᶜ.ne_of_adj hyw
    have hne3 : x ≠ w := Gᶜ.ne_of_adj hxw
    have := hα _ (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption) hI
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne3]),
      Finset.card_insert_of_notMem (by simp [hne2]), Finset.card_singleton] at this
    omega
  have hαL : AlphaLe Gᶜ W 8 := by
    intro S hS hI
    rw [indep_compl_iff] at hI
    by_contra h
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := S) (n := 9) (by omega)
    exact hK ⟨B, hB.trans hS, hBc, hI.mono hB⟩
  exact no_regular18 hT hαL hc hreg

/-- One ladder step: if no set of level `a` has `n` vertices, every vertex of a level-`a+1` set
misses fewer than `n` others. -/
lemma dg_ge_of_empty {a n : ℕ} (E : ∀ W : Finset V, Fam G a W → n ≤ W.card → False)
    {W : Finset V} (hW : Fam G (a + 1) W) : ∀ x ∈ W, W.card - n ≤ dg G x W := by
  intro x hx
  have h1 : (nn G x W).card < n := by
    by_contra h; exact E _ (fam_nn hW hx) (by omega)
  have := card_split (G := G) hx
  omega

theorem empty3 (W : Finset V) (hW : Fam G 3 W) (hc : 28 ≤ W.card) : False := by
  obtain ⟨W, -, hc, hW⟩ := hW.exists_card hc
  have hdg := dg_ge_of_empty (a := 2) (n := 18) empty2 hW
  rw [hc] at hdg
  have hP := P_ge_of_dg hdg
  have hDW := hW.2.1 W subset_rfl
  rw [hc, t9_28] at hDW
  rw [hc] at hP
  omega

end Erdos617.R9

-- ===== R9/Main.lean =====

/-!
# Erdős Problem 617, r = 9

Every 9-colouring of the edges of `K₈₂` has ten vertices whose `K₁₀` misses a colour
(Sneiderman's theorem for nine colours), assuming two finite claims that Sneiderman settles by
computer, stated as `H26` and `H27`:

* `H26`: the minimum-degree ≥ 8 part of the 26-vertex floor `P₃(26) ≥ 121`;
* `H27`: the minimum-degree ≥ 9 part of the emptiness of `𝒫₃(27)`.

Both are stated for the family `Fam 3` (ten-set cap, colour density, independence number at
most three, no `K₉`), which is the family in which Sneiderman proves them. Everything else is
proved here: the lower-degree branches of both claims (via the ladder), the 37-vertex bridge
`P₄(37) ≥ 192`, Turán's bound, the recursion, the `K₉` peeling and Brooks's theorem.

## Outline

Take a least colour `G`: at most 369 edges, `α ≤ 9`, every ten-set spans at most 37 of its
edges, and the other eight colours satisfy Turán's bound on every vertex set. Minimum degree
nine makes `G` 9-regular, and Brooks's theorem gives an independent ten-set. Otherwise a vertex
of degree `d ≤ 8` leaves `81 - d` non-neighbours; peeling `K₉`s (36 edges each) through levels
eight to four meets the floor tables, and levels three, two and one are empty.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Erdos617.R9

open Erdos617
open Erdos617.R8 (P_add_P_compl dg_add_dg_compl accounting0)

/-- **First finite hypothesis.** No 26-vertex set of the level-3 family has minimum degree at
least eight and at most 120 edges (the degree-8 and degree-9 branches of Sneiderman's
26-vertex floor). -/
def H26 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
    Fam G 3 W → W.card = 26 → (∀ x ∈ W, 8 ≤ dg G x W) → P G W ≤ 240 → False

/-- **Second finite hypothesis.** No 27-vertex set of the level-3 family has minimum degree at
least nine (Sneiderman's two-row exclusion at degree nine and his regular endpoint). -/
def H27 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
    Fam G 3 W → W.card = 27 → (∀ x ∈ W, 9 ≤ dg G x W) → False

section floors

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The 26-vertex floor** `P₃(26) ≥ 121`. -/
theorem floor26 (H : H26) (W : Finset V) (hW : Fam G 3 W) (hc : W.card = 26) :
    242 ≤ P G W := by
  by_contra hlt
  rw [not_le] at hlt
  have hmin := dg_ge_of_empty (a := 2) (n := 18) empty2 hW
  rw [hc] at hmin
  obtain ⟨k, hk⟩ := P_even (G := G) W
  exact H V G W hW hc (fun x hx => by have := hmin x hx; omega) (by omega)

/-- **The 27-vertex emptiness** `𝒫₃(27) = ∅`. -/
theorem floor27 (H : H27) (W : Finset V) (hW : Fam G 3 W) (hc : W.card = 27) : False := by
  have hmin := dg_ge_of_empty (a := 2) (n := 18) empty2 hW
  rw [hc] at hmin
  exact H V G W hW hc (fun x hx => by have := hmin x hx; omega)

theorem empty3' (H : H27) (W : Finset V) (hW : Fam G 3 W) (hc : 27 ≤ W.card) : False := by
  rcases Nat.eq_or_lt_of_le hc with h | h
  · exact floor27 H W hW h.symm
  · exact empty3 W hW (by omega)

lemma t9_11 : t9 11 = 4 := by decide

/-- **The bridge** `P₄(37) ≥ 192` (Sneiderman, Lemma 9.1). -/
theorem bridge37 (H26' : H26) (H27' : H27) (W : Finset V) (hW : Fam G 4 W) (hc : W.card = 37) :
    384 ≤ P G W := by
  by_contra hlt
  rw [not_le] at hlt
  have hmin := dg_ge_of_empty (a := 3) (n := 27) (empty3' H27') hW
  rw [hc] at hmin
  have hmin' : ∀ x ∈ W, 10 ≤ dg G x W := fun x hx => by have := hmin x hx; omega
  obtain ⟨v, hv, hdv⟩ : ∃ v ∈ W, dg G v W = 10 := by
    by_contra hno
    have h11 : ∀ x ∈ W, 11 ≤ dg G x W := fun x hx => by
      have := hmin' x hx
      by_contra h
      exact hno ⟨x, hx, by omega⟩
    have := P_ge_of_dg h11
    omega
  have hsplit := card_split (G := G) hv
  have hBc : (nn G v W).card = 26 := by omega
  have hAc : (nb G v W).card = 10 := by rw [card_nb, hdv]
  have hAW := nb_subset (G := G) v W
  -- the non-neighbourhood is a 26-vertex member of the level-3 family
  have hB := floor26 H26' _ (fam_nn hW hv) hBc
  -- the density on `{v} ∪ A`
  have hvA := v_not_mem_nb (G := G) v W
  have hD := hW.2.1 _ (Finset.insert_subset hv hAW)
  rw [Finset.card_insert_of_notMem hvA, hAc, t9_11, P_insert hvA] at hD
  have hdvA : dg G v (nb G v W) = 10 := by
    rw [dg_eq_card_of_clq (fun x hx => (mem_nb.mp hx).2), hAc]
  rw [hdvA] at hD
  have hcA := P_add_P_compl (G := G) (nb G v W)
  rw [hAc] at hcA
  -- each `a ∈ A` has at least as many neighbours in `B` as non-neighbours in `A`
  have hper : ∀ x ∈ nb G v W, dg Gᶜ x (nb G v W) ≤ dg G x (nn G v W) := by
    intro x hx
    have h1 := dg_split hv hx
    have h2 := dg_add_dg_compl (G := G) hx
    have h3 := hmin' x (hAW hx)
    rw [hAc] at h2
    omega
  have hcr : P Gᶜ (nb G v W) ≤ cr G (nb G v W) (nn G v W) := by
    rw [P_eq_sum]; unfold cr; exact Finset.sum_le_sum hper
  have hPW := P_split (G := G) hv
  omega

end floors

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Turán's bound -/

lemma holds_trow1 : Holds G (fun W => AlphaLe G W 1) trow1 := by
  intro W hW
  have hP := P_of_clq (clq_of_alpha1 hW)
  by_cases hm : W.card < 83
  · have key : ∀ m < 83, trow1.getD m (some 0) = some (m * (m - 1)) := by decide
    rw [key _ hm, hP]; exact le_rfl
  · rw [getD_of_length_le (by simp [trow1]; omega)]; exact Nat.zero_le _

lemma holds_trow2 : Holds G (fun W => AlphaLe G W 2) trow2 :=
  step_sound (fun W => AlphaLe G W 1) (fun W => AlphaLe G W 2)
    (by decide : rowCheck (fun d => d * (d + 1)) trow1 trow2 (fun _ => false) = true)
    holds_trow1 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow3 : Holds G (fun W => AlphaLe G W 3) trow3 :=
  step_sound (fun W => AlphaLe G W 2) (fun W => AlphaLe G W 3)
    (by decide : rowCheck (fun d => d * (d + 1)) trow2 trow3 (fun _ => false) = true)
    holds_trow2 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow4 : Holds G (fun W => AlphaLe G W 4) trow4 :=
  step_sound (fun W => AlphaLe G W 3) (fun W => AlphaLe G W 4)
    (by decide : rowCheck (fun d => d * (d + 1)) trow3 trow4 (fun _ => false) = true)
    holds_trow3 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow5 : Holds G (fun W => AlphaLe G W 5) trow5 :=
  step_sound (fun W => AlphaLe G W 4) (fun W => AlphaLe G W 5)
    (by decide : rowCheck (fun d => d * (d + 1)) trow4 trow5 (fun _ => false) = true)
    holds_trow4 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow6 : Holds G (fun W => AlphaLe G W 6) trow6 :=
  step_sound (fun W => AlphaLe G W 5) (fun W => AlphaLe G W 6)
    (by decide : rowCheck (fun d => d * (d + 1)) trow5 trow6 (fun _ => false) = true)
    holds_trow5 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow7 : Holds G (fun W => AlphaLe G W 7) trow7 :=
  step_sound (fun W => AlphaLe G W 6) (fun W => AlphaLe G W 7)
    (by decide : rowCheck (fun d => d * (d + 1)) trow6 trow7 (fun _ => false) = true)
    holds_trow6 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow8 : Holds G (fun W => AlphaLe G W 8) trow8 :=
  step_sound (fun W => AlphaLe G W 7) (fun W => AlphaLe G W 8)
    (by decide : rowCheck (fun d => d * (d + 1)) trow7 trow8 (fun _ => false) = true)
    holds_trow7 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow9 : Holds G (fun W => AlphaLe G W 9) trow9 :=
  step_sound (fun W => AlphaLe G W 8) (fun W => AlphaLe G W 9)
    (by decide : rowCheck (fun d => d * (d + 1)) trow8 trow9 (fun _ => false) = true)
    holds_trow8 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

/-- Turán's bound for independence number nine, as used in `Dens`. -/
lemma turan9 {W : Finset V} (h : AlphaLe G W 9) : t9 W.card ≤ P G W := by
  have h' := holds_trow9 W h
  unfold t9
  cases e : trow9.getD W.card (some 0) with
  | none => rw [e] at h'; exact h'.elim
  | some b => rw [e] at h'; exact h'

/-! ### Peeling nine-cliques -/

variable (G) in
/-- No subset of `W0` with independence number at most `k` has `n` vertices and at most `b`
doubled edges. -/
def Good (W0 : Finset V) (k n b : ℕ) : Prop :=
  ∀ R ⊆ W0, AlphaLe G R k → R.card = n → P G R ≤ b → False

section chain

variable {W0 : Finset V} (hCap : Cap10 G W0) (hDen : Dens G W0)

include hCap hDen in
lemma good_step {k n b : ℕ} (hk : k ≤ 7)
    (hfl : ∀ R ⊆ W0, Fam G (k + 1) R → R.card = n → P G R ≤ b → False)
    (hnext : Good G W0 k (n - 9) (b - 72)) : Good G W0 (k + 1) n b := by
  intro R hR hα hn hP
  by_cases hK : HasK9 G R
  · obtain ⟨B, hBR, hBc, hq⟩ := hK
    have h1 := peel9_alpha (hCap.mono hR) hα hk hBR hBc hq
    have h2 := peel9_P hBR hBc hq
    have h3 := peel9_card hBR hBc
    exact hnext (R \ B) (Finset.sdiff_subset.trans hR) h1 (by omega) (by omega)
  · exact hfl R hR ⟨hCap.mono hR, hDen.mono hR, hα, hK⟩ hn hP

include hCap in
lemma good1 {n b : ℕ} (hn : 10 ≤ n) : Good G W0 1 n b := by
  intro R hR hα hc _
  exact hCap.not_clq10 hR (by omega) (clq_of_alpha1 hα)

include hCap hDen in
lemma good2 {n b : ℕ} (hn : 19 ≤ n) : Good G W0 2 n b :=
  good_step hCap hDen (k := 1) (by norm_num) (fun R _ hF hc _ => empty2 R hF (by omega))
    (good1 hCap (by omega))

include hCap hDen in
lemma good3 {n b : ℕ} (hn : 28 ≤ n) : Good G W0 3 n b :=
  good_step hCap hDen (k := 2) (by norm_num) (fun R _ hF hc _ => empty3 R hF (by omega))
    (good2 hCap hDen (by omega))

lemma floor_of_holds {k n b : ℕ} {t : List (Option ℕ)} (h : Holds G (Fam G k) t)
    (ht : b < (t.getD n (some 0)).getD (b + 1)) :
    ∀ R ⊆ W0, Fam G k R → R.card = n → P G R ≤ b → False := by
  intro R _ hF hn hP
  have h' := h R hF
  rw [hn] at h'
  cases e : t.getD n (some 0) with
  | none => rw [e] at h'; exact h'
  | some c =>
    rw [e] at h' ht
    simp only [Ok] at h'
    simp only [Option.getD_some] at ht
    omega

variable (E2 : ∀ W : Finset V, Fam G 2 W → 18 ≤ W.card → False)
  (E3 : ∀ W : Finset V, Fam G 3 W → 28 ≤ W.card → False)
  (F26 : ∀ W : Finset V, Fam G 3 W → W.card = 26 → 242 ≤ P G W)
  (F27 : ∀ W : Finset V, Fam G 3 W → W.card = 27 → False)
  (F37 : ∀ W : Finset V, Fam G 4 W → W.card = 37 → 384 ≤ P G W)

include hCap hDen E2 E3 F26 F27 F37 in
/-- The non-neighbourhood of a vertex of degree `d ≤ 8` in the least colour is impossible. -/
lemma good8 {d : ℕ} (hd : d ≤ 8) : Good G W0 8 (81 - d) (738 - d * (d + 1)) := by
  have h8 : ∀ {n b : ℕ}, b < (row8.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 8 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row8 E2 E3 F26 F27 F37) ht
  have h7 : ∀ {n b : ℕ}, b < (row7.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 7 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row7 E2 E3 F26 F27 F37) ht
  have h6 : ∀ {n b : ℕ}, b < (row6.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 6 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row6 E2 E3 F26 F27 F37) ht
  have h5 : ∀ {n b : ℕ}, b < (row5.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 5 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row5 E2 E3 F26 F27 F37) ht
  have h4 : ∀ {n b : ℕ}, b < (row4.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 4 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row4 E2 E3 F26 F27 F37) ht
  interval_cases d <;>
  exact good_step hCap hDen (k := 7) (by norm_num) (h8 (by decide))
    (good_step hCap hDen (k := 6) (by norm_num) (h7 (by decide))
      (good_step hCap hDen (k := 5) (by norm_num) (h6 (by decide))
        (good_step hCap hDen (k := 4) (by norm_num) (h5 (by decide))
          (good_step hCap hDen (k := 3) (by norm_num) (h4 (by decide))
            (good3 hCap hDen (by norm_num))))))

end chain

/-! ### The least colour -/

/-- A least colour class of a counterexample on 82 vertices does not exist. -/
lemma least_colour9 (H26' : H26) (H27' : H27) (G : SimpleGraph (Fin 82)) [DecidableRel G.Adj]
    (hCap : Cap10 G univ) (hDen : Dens G univ) (hα : AlphaLe G univ 9) (hc : P G univ ≤ 738) :
    False := by
  obtain ⟨v, -, hmin⟩ := exists_mindeg (G := G) (W := univ) Finset.univ_nonempty
  have hmin' : ∀ x ∈ (univ : Finset (Fin 82)), dg G v univ ≤ dg G x univ := hmin
  have hv := Finset.mem_univ v
  by_cases hd : dg G v univ ≤ 8
  · have hUα : AlphaLe G (nn G v univ) 8 := alpha_nn hv hα
    have hUc : (nn G v univ).card = 81 - dg G v univ := by
      have := card_split (G := G) hv; rw [Finset.card_univ, Fintype.card_fin] at this; omega
    have hacc := accounting0 (G := G) hv hmin'
    exact good8 hCap hDen empty2 empty3 (floor26 H26') (floor27 H27') (bridge37 H26' H27') hd
      (nn G v univ) (Finset.subset_univ _) hUα hUc (by omega)
  · -- otherwise the colour graph is 9-regular, and Brooks's theorem applies
    have hdeg : ∀ x, dg G x univ ≤ 9 := by
      intro x
      have hsum := Finset.add_sum_erase (univ : Finset (Fin 82)) (fun y => dg G y univ)
        (Finset.mem_univ x)
      have hrest : 9 * 81 ≤ ∑ y ∈ (univ : Finset (Fin 82)).erase x, dg G y univ := by
        calc 9 * 81 = ∑ _y ∈ (univ : Finset (Fin 82)).erase x, 9 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
          _ ≤ _ := Finset.sum_le_sum (fun y _ => by have := hmin y (Finset.mem_univ y); omega)
      have : P G univ = ∑ y ∈ (univ : Finset (Fin 82)), dg G y univ := rfl
      omega
    have hfree : G.CliqueFree 10 := by
      intro s hs
      rw [SimpleGraph.isNClique_iff] at hs
      have hq : Clq G s := fun x hx y hy hxy => hs.1 hx hy hxy
      exact hCap.not_clq10 (Finset.subset_univ _) (by rw [hs.2]) hq
    have hdegG : ∀ x, G.degree x ≤ 9 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
        ← dg_eq_card]
      exact hdeg x
    have hcol : G.Colorable 9 :=
      SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree (by norm_num) hdegG hfree
    obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_of_colorable (n := 10) hcol (by simp)
    have hI : Indep G s := fun x hx y hy hxy => hs.isIndepSet hx hy hxy
    have := hα s (Finset.subset_univ _) hI
    rw [hs.card_eq] at this
    omega

/-- **Erdős Problem 617 for nine colours**, assuming the finite claims `H26` and `H27`. -/
theorem erdos617_nine_of (H26' : H26) (H27' : H27) (χ : Sym2 (Fin 82) → Fin 9) :
    ∃ S : Finset (Fin 82), S.card = 10 ∧ ∃ c : Fin 9, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c := by
  by_contra hno
  push Not at hno
  have hα : ∀ c, AlphaLe (colourGraph χ c) univ 9 := by
    intro c S _ hI
    by_contra h
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := 10) (by omega)
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno T hTc c
    exact hI x (hTS hx) y (hTS hy) hxy ((colourGraph_adj χ c x y).mpr ⟨hxy, hc⟩)
  have hCap : ∀ c, Cap10 (colourGraph χ c) univ := by
    intro c S _ hSc
    have hsum := sum_P_colours χ S
    rw [hSc] at hsum
    have hge : ∀ c' ∈ (univ : Finset (Fin 9)).erase c, 2 ≤ P (colourGraph χ c') S := by
      intro c' _
      obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno S hSc c'
      have hpair : ({x, y} : Finset (Fin 82)) ⊆ S := Finset.insert_subset hx
        (Finset.singleton_subset_iff.mpr hy)
      have h1 := Finset.sum_le_sum_of_subset (f := fun z => dg (colourGraph χ c') z S) hpair
      rw [Finset.sum_insert (by simpa using hxy), Finset.sum_singleton] at h1
      have hadj : (colourGraph χ c').Adj x y := (colourGraph_adj χ c' x y).mpr ⟨hxy, hc⟩
      have h2 := dg_pos_of_adj (G := colourGraph χ c') hy hadj
      have h3 := dg_pos_of_adj (G := colourGraph χ c') hx hadj.symm
      rw [P_eq_sum]; omega
    have h4 : 2 * 8 ≤ ∑ c' ∈ (univ : Finset (Fin 9)).erase c, P (colourGraph χ c') S := by
      calc 2 * 8 = ∑ _c' ∈ (univ : Finset (Fin 9)).erase c, 2 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
        _ ≤ _ := Finset.sum_le_sum hge
    have h5 := Finset.add_sum_erase (univ : Finset (Fin 9))
      (fun c' => P (colourGraph χ c') S) (Finset.mem_univ c)
    omega
  have hDen : ∀ c, Dens (colourGraph χ c) univ := by
    intro c S _
    have hsum := sum_P_colours χ S
    have hge : ∀ c' ∈ (univ : Finset (Fin 9)).erase c, t9 S.card ≤ P (colourGraph χ c') S :=
      fun c' _ => turan9 ((hα c').mono (Finset.subset_univ S))
    have h4 : t9 S.card * 8 ≤ ∑ c' ∈ (univ : Finset (Fin 9)).erase c, P (colourGraph χ c') S := by
      calc t9 S.card * 8 = ∑ _c' ∈ (univ : Finset (Fin 9)).erase c, t9 S.card := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]
            simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hge
    have h5 := Finset.add_sum_erase (univ : Finset (Fin 9))
      (fun c' => P (colourGraph χ c') S) (Finset.mem_univ c)
    omega
  obtain ⟨c, hc⟩ : ∃ c, P (colourGraph χ c) univ ≤ 738 := by
    by_contra h
    push Not at h
    have hsum := sum_P_colours (k := 9) χ (univ : Finset (Fin 82))
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have : ∑ _c : Fin 9, 739 ≤ ∑ c : Fin 9, P (colourGraph χ c) univ :=
      Finset.sum_le_sum (fun c _ => h c)
    simp at this; omega
  exact least_colour9 H26' H27' (colourGraph χ c) (hCap c) (hDen c) (hα c) hc

/-- Erdős Problem 617 holds for `r = 9`, given the finite claims `H26` and `H27`. -/
theorem statement_nine_of (H26' : H26) (H27' : H27) : Statement 9 := erdos617_nine_of H26' H27'

end Erdos617.R9

-- ===== bridge to the Mathlib-only statement =====
namespace Erdos617.R9
open Erdos617

lemma P_eq_card_pairs {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : P G S = ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card := by
  rw [Finset.card_filter, Finset.sum_product]; rfl

lemma t9_eq : ∀ n ≤ 27, t9 n = 9 * (n / 9) * (n / 9 - 1) + 2 * (n / 9) * (n % 9) := by decide

lemma h26_of_mathlib (H26m : (∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
      W.card = 26 →
      (∀ s ⊆ W, G.IsIndepSet (s : Set V) → s.card ≤ 3) →
      (∀ s ⊆ W, G.IsClique (s : Set V) → s.card ≤ 8) →
      (∀ s ⊆ W, s.card = 10 → ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card ≤ 74) →
      (∀ s ⊆ W, ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card +
        8 * (9 * (s.card / 9) * (s.card / 9 - 1) + 2 * (s.card / 9) * (s.card % 9)) ≤
          s.card * (s.card - 1)) →
      (∀ x ∈ W, 8 ≤ (W.filter (G.Adj x)).card) → ((W ×ˢ W).filter (fun p => G.Adj p.1 p.2)).card ≤ 240 → False)) : H26 := by
  intro V _ G _ W hW hc hdeg hP
  refine H26m V G W hc ?_ ?_ ?_ ?_ ?_ (by rw [← P_eq_card_pairs]; exact hP)
  · intro s hs hI
    exact hW.2.2.1 s hs (fun x hx y hy hxy => hI hx hy hxy)
  · intro s hs hq
    by_contra h
    obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq (s := s) (n := 9) (by omega)
    exact hW.2.2.2 ⟨T, hTs.trans hs, hTc, fun x hx y hy hxy => hq (hTs hx) (hTs hy) hxy⟩
  · intro s hs hsc
    rw [← P_eq_card_pairs]; exact hW.1 s hs hsc
  · intro s hs
    have h1 := hW.2.1 s hs
    have hsc : s.card ≤ 26 := hc ▸ Finset.card_le_card hs
    rw [← P_eq_card_pairs, ← t9_eq _ (by omega)]; exact h1
  · intro x hx
    rw [← dg_eq_card]; exact hdeg x hx

lemma h27_of_mathlib (H27m : (∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
      W.card = 27 →
      (∀ s ⊆ W, G.IsIndepSet (s : Set V) → s.card ≤ 3) →
      (∀ s ⊆ W, G.IsClique (s : Set V) → s.card ≤ 8) →
      (∀ s ⊆ W, s.card = 10 → ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card ≤ 74) →
      (∀ s ⊆ W, ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card +
        8 * (9 * (s.card / 9) * (s.card / 9 - 1) + 2 * (s.card / 9) * (s.card % 9)) ≤
          s.card * (s.card - 1)) →
      (∀ x ∈ W, 9 ≤ (W.filter (G.Adj x)).card) → False)) : H27 := by
  intro V _ G _ W hW hc hdeg
  refine H27m V G W hc ?_ ?_ ?_ ?_ ?_
  · intro s hs hI
    exact hW.2.2.1 s hs (fun x hx y hy hxy => hI hx hy hxy)
  · intro s hs hq
    by_contra h
    obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq (s := s) (n := 9) (by omega)
    exact hW.2.2.2 ⟨T, hTs.trans hs, hTc, fun x hx y hy hxy => hq (hTs hx) (hTs hy) hxy⟩
  · intro s hs hsc
    rw [← P_eq_card_pairs]; exact hW.1 s hs hsc
  · intro s hs
    have h1 := hW.2.1 s hs
    have hsc : s.card ≤ 27 := hc ▸ Finset.card_le_card hs
    rw [← P_eq_card_pairs, ← t9_eq _ (by omega)]; exact h1
  · intro x hx
    rw [← dg_eq_card]; exact hdeg x hx

end Erdos617.R9

theorem solution
    (H26m : (∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
      W.card = 26 →
      (∀ s ⊆ W, G.IsIndepSet (s : Set V) → s.card ≤ 3) →
      (∀ s ⊆ W, G.IsClique (s : Set V) → s.card ≤ 8) →
      (∀ s ⊆ W, s.card = 10 → ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card ≤ 74) →
      (∀ s ⊆ W, ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card +
        8 * (9 * (s.card / 9) * (s.card / 9 - 1) + 2 * (s.card / 9) * (s.card % 9)) ≤
          s.card * (s.card - 1)) →
      (∀ x ∈ W, 8 ≤ (W.filter (G.Adj x)).card) → ((W ×ˢ W).filter (fun p => G.Adj p.1 p.2)).card ≤ 240 → False))
    (H27m : (∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
      W.card = 27 →
      (∀ s ⊆ W, G.IsIndepSet (s : Set V) → s.card ≤ 3) →
      (∀ s ⊆ W, G.IsClique (s : Set V) → s.card ≤ 8) →
      (∀ s ⊆ W, s.card = 10 → ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card ≤ 74) →
      (∀ s ⊆ W, ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card +
        8 * (9 * (s.card / 9) * (s.card / 9 - 1) + 2 * (s.card / 9) * (s.card % 9)) ≤
          s.card * (s.card - 1)) →
      (∀ x ∈ W, 9 ≤ (W.filter (G.Adj x)).card) → False)) :
    ∀ χ : Sym2 (Fin 82) → Fin 9, ∃ S : Finset (Fin 82), S.card = 10 ∧
      ∃ c : Fin 9, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c :=
  fun χ => Erdos617.R9.erdos617_nine_of (Erdos617.R9.h26_of_mathlib H26m)
    (Erdos617.R9.h27_of_mathlib H27m) χ
