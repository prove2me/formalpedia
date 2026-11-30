-- Prove2me | solution 1 for SparseIncidenceHom.WidthComparison.fractional_separator_cost_le_adaptive_width
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:30:08.120846+00:00
-- url     : https://prove2.me/submissions/b60692c1-d432-41ac-87f9-4ee57fe0bc3c

import Mathlib
import Definitions.hex_66.hex_43.Def_SparseIncidenceHom_WidthComparison_Separators
import Definitions.hex_58.hex_0b.Def_SparseIncidenceHom_Lanzinger_Formalized3

open Finset

noncomputable section

namespace SparseIncidenceHom.WidthComparison.Transfer

open Classical

variable {V : Type} [Fintype V]

def encV (v : V) : ℕ := (Fintype.equivFin V v : ℕ)

lemma encV_inj : Function.Injective (encV (V := V)) := by
  intro a b h
  exact (Fintype.equivFin V).injective (Fin.ext h)

lemma encV_lt (v : V) : encV v < Fintype.card V := (Fintype.equivFin V v).isLt

lemma exists_encV {n : ℕ} (h : n < Fintype.card V) : ∃ v : V, encV v = n :=
  ⟨(Fintype.equivFin V).symm ⟨n, h⟩, by simp [encV]⟩

def img (X : Set V) : Finset ℕ := (Finset.univ.filter (· ∈ X)).image encV

lemma mem_img {X : Set V} {n : ℕ} : n ∈ img X ↔ ∃ v ∈ X, encV v = n := by
  simp [img]

lemma encV_mem_img {X : Set V} {v : V} : encV v ∈ img X ↔ v ∈ X := by
  rw [mem_img]
  constructor
  · rintro ⟨u, hu, h⟩
    rwa [← encV_inj h]
  · intro h; exact ⟨v, h, rfl⟩

lemma img_mono {X Y : Set V} (h : X ⊆ Y) : img X ⊆ img Y := by
  intro n hn
  obtain ⟨v, hv, rfl⟩ := mem_img.1 hn
  exact encV_mem_img.2 (h hv)

lemma img_preimage {S : Finset ℕ} (hS : S ⊆ range (Fintype.card V)) :
    img {v : V | encV v ∈ S} = S := by
  ext n
  rw [mem_img]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hn
    obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 (hS hn))
    exact ⟨v, hn, rfl⟩

lemma sum_img (X : Set V) (w : ℕ → ℝ) :
    ∑ n ∈ img X, w n = ∑ v : V, if v ∈ X then w (encV v) else 0 := by
  rw [img, sum_image (fun a _ b _ h => encV_inj h), sum_filter]

variable (H : FiniteHypergraph V)

def encE (e : Edge H) : ℕ := (Fintype.equivFin (Edge H) e : ℕ)

lemma encE_inj : Function.Injective (encE H) := by
  intro a b h
  exact (Fintype.equivFin (Edge H)).injective (Fin.ext h)

lemma encE_lt (e : Edge H) : encE H e < Fintype.card (Edge H) :=
  (Fintype.equivFin (Edge H) e).isLt

lemma exists_encE {n : ℕ} (h : n < Fintype.card (Edge H)) : ∃ e : Edge H, encE H e = n :=
  ⟨(Fintype.equivFin (Edge H)).symm ⟨n, h⟩, by simp [encE]⟩

lemma sum_range_edges (g : ℕ → ℝ) :
    ∑ i ∈ range (Fintype.card (Edge H)), g i = ∑ e : Edge H, g (encE H e) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp (Fintype.equivFin (Edge H)) (fun i => g i)).symm

def edgeOf (i : ℕ) : Finset ℕ :=
  if h : ∃ e : Edge H, encE H e = i then img h.choose.val else ∅

lemma edgeOf_encE (e : Edge H) : edgeOf H (encE H e) = img e.val := by
  have h : ∃ e' : Edge H, encE H e' = encE H e := ⟨e, rfl⟩
  rw [edgeOf, dif_pos h, encE_inj H h.choose_spec]

def toPaper : Paper.Hypergraph where
  vertices := range (Fintype.card V)
  edges := range (Fintype.card (Edge H))
  edge := edgeOf H
  edge_subset := by
    intro i hi n hn
    obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
    rw [edgeOf_encE] at hn
    obtain ⟨v, -, rfl⟩ := mem_img.1 hn
    exact mem_range.2 (encV_lt v)
  edge_nonempty := by
    intro i hi
    obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
    rw [edgeOf_encE]
    obtain ⟨v, hv⟩ := H.edge_nonempty e.val e.prop
    exact ⟨encV v, encV_mem_img.2 hv⟩
  no_isolated := by
    intro n hn
    obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
    obtain ⟨e, he, hve⟩ := H.covered v
    refine ⟨encE H ⟨e, he⟩, mem_range.2 (encE_lt H _), ?_⟩
    rw [edgeOf_encE]
    exact encV_mem_img.2 hve

@[simp] lemma toPaper_vertices : (toPaper H).vertices = range (Fintype.card V) := rfl
@[simp] lemma toPaper_edges : (toPaper H).edges = range (Fintype.card (Edge H)) := rfl
@[simp] lemma toPaper_edge (i : ℕ) : (toPaper H).edge i = edgeOf H i := rfl

lemma encE_mem_edges (e : Edge H) : encE H e ∈ (toPaper H).edges :=
  mem_range.2 (encE_lt H e)

lemma encV_mem_vertices (v : V) : encV v ∈ (toPaper H).vertices :=
  mem_range.2 (encV_lt v)

lemma encV_mem_edge (v : V) (e : Edge H) : encV v ∈ (toPaper H).edge (encE H e) ↔ v ∈ e.val := by
  rw [toPaper_edge, edgeOf_encE, encV_mem_img]

lemma cover_sum (y : ℕ → ℝ) (v : V) :
    ∑ e ∈ (toPaper H).edges.filter (fun e => encV v ∈ (toPaper H).edge e), y e =
      ∑ e : Edge H, if v ∈ e.val then y (encE H e) else 0 := by
  rw [sum_filter, toPaper_edges, sum_range_edges]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [if_congr (encV_mem_edge H v e) rfl rfl]

def pushE (y : Edge H → ℝ) (i : ℕ) : ℝ :=
  if h : ∃ e : Edge H, encE H e = i then y h.choose else 0

lemma pushE_encE (y : Edge H → ℝ) (e : Edge H) : pushE H y (encE H e) = y e := by
  have h : ∃ e' : Edge H, encE H e' = encE H e := ⟨e, rfl⟩
  rw [pushE, dif_pos h, encE_inj H h.choose_spec]

lemma reachable_induce_of_walk {W : Type} {G : SimpleGraph W} {S : Set W} :
    ∀ {s t : W} (p : G.Walk s t) (hp : ∀ u ∈ p.support, u ∈ S),
      (G.induce S).Reachable ⟨s, hp s p.start_mem_support⟩ ⟨t, hp t p.end_mem_support⟩
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons (v := m) hadj q, hp => by
      have hq : ∀ u ∈ q.support, u ∈ S := fun u hu => hp u (by simp [hu])
      have h1 : (G.induce S).Adj ⟨_, hp _ (SimpleGraph.Walk.start_mem_support _)⟩
          ⟨m, hq m q.start_mem_support⟩ := hadj
      exact h1.reachable.trans (reachable_induce_of_walk q hq)

def toPaperDec {n : ℕ} (D : TreeDecomposition H n) : (toPaper H).TreeDecomposition n where
  tree := D.tree
  isTree := D.isTree
  bag t := img (D.bag t)
  bag_subset t n hn := by
    obtain ⟨v, -, rfl⟩ := mem_img.1 hn
    exact encV_mem_vertices H v
  edge_covered := by
    intro i hi
    obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
    obtain ⟨t, ht⟩ := D.edge_covered e
    exact ⟨t, by rw [toPaper_edge, edgeOf_encE]; exact img_mono ht⟩
  vertex_covered := by
    intro n hn
    obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
    obtain ⟨t, ht⟩ := D.vertex_covered v
    exact ⟨t, encV_mem_img.2 ht⟩
  running_intersection := by
    intro n hn
    obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
    rintro ⟨s, hs⟩ ⟨t, ht⟩
    have hs' : v ∈ D.bag s := encV_mem_img.1 hs
    have ht' : v ∈ D.bag t := encV_mem_img.1 ht
    obtain ⟨p, hp⟩ := D.vertex_connected v s t hs' ht'
    exact reachable_induce_of_walk (S := {t | encV v ∈ img (D.bag t)}) p
      (fun u hu => encV_mem_img.2 (hp u hu))

lemma walk_of_induce {W : Type} {G : SimpleGraph W} {S : Set W} :
    ∀ {a b : S} (q : (G.induce S).Walk a b), ∃ p : G.Walk a.1 b.1, ∀ u ∈ p.support, u ∈ S
  | _, _, .nil => ⟨.nil, by simp⟩
  | a, _, .cons (v := m) hadj q => by
      obtain ⟨p, hp⟩ := walk_of_induce q
      have hadj' : G.Adj a.1 m.1 := hadj
      refine ⟨.cons hadj' p, fun u hu => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact a.2
      · exact hp u hu

def ofPaperDec {n : ℕ} (D : (toPaper H).TreeDecomposition n) : TreeDecomposition H n where
  tree := D.tree
  isTree := D.isTree
  bag t := {v | encV v ∈ D.bag t}
  edge_covered := by
    intro e
    obtain ⟨t, ht⟩ := D.edge_covered (encE H e) (encE_mem_edges H e)
    refine ⟨t, fun v hv => ?_⟩
    exact ht ((encV_mem_edge H v e).2 hv)
  vertex_covered := by
    intro v
    exact D.vertex_covered (encV v) (encV_mem_vertices H v)
  vertex_connected := by
    intro v s t hs ht
    have hc := D.running_intersection (encV v) (encV_mem_vertices H v)
    obtain ⟨q⟩ := hc ⟨s, hs⟩ ⟨t, ht⟩
    exact walk_of_induce q

lemma optimalWidth_eq (bP : Finset ℕ → ℝ) (bV : Set V → ℝ)
    (h : ∀ X : Set V, bP (img X) = bV X) :
    (toPaper H).optimalWidth bP = optimalWidth H bV := by
  unfold Paper.Hypergraph.optimalWidth optimalWidth
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, D, rfl⟩
    refine ⟨n, ofPaperDec H D, ?_⟩
    unfold Paper.Hypergraph.TreeDecomposition.bagWidth decompositionWidth
    congr 1
    ext c
    simp only [Set.mem_range]
    refine exists_congr fun t => ?_
    have : img ((ofPaperDec H D).bag t) = D.bag t := img_preimage (D.bag_subset t)
    rw [← h, this]
  · rintro ⟨n, D, rfl⟩
    refine ⟨n, toPaperDec H D, ?_⟩
    unfold Paper.Hypergraph.TreeDecomposition.bagWidth decompositionWidth
    congr 1
    ext c
    simp only [Set.mem_range]
    refine exists_congr fun t => ?_
    rw [← h]
    rfl

def pushV (w : V → ℝ) (n : ℕ) : ℝ :=
  if h : ∃ v : V, encV v = n then w h.choose else 0

lemma pushV_encV (w : V → ℝ) (v : V) : pushV w (encV v) = w v := by
  have h : ∃ v' : V, encV v' = encV v := ⟨v, rfl⟩
  rw [pushV, dif_pos h, encV_inj h.choose_spec]

lemma modularValue_img (w : ℕ → ℝ) (X : Set V) :
    Paper.Hypergraph.modularValue w (img X) = modularCost (fun v => w (encV v)) X := by
  unfold Paper.Hypergraph.modularValue modularCost
  rw [sum_img]

lemma adw_eq : (toPaper H).adw = adaptiveWidth H := by
  unfold Paper.Hypergraph.adw adaptiveWidth
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    refine ⟨fun v => w (encV v), ⟨fun v => hw0 _, fun e => ?_⟩, ?_⟩
    · have := hw1 (encE H e) (encE_mem_edges H e)
      rw [toPaper_edge, edgeOf_encE, sum_img] at this
      exact this
    · exact optimalWidth_eq H _ _ (modularValue_img w)
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    refine ⟨pushV w, ⟨fun n => ?_, fun i hi => ?_⟩, ?_⟩
    · unfold pushV; split_ifs
      · exact hw0 _
      · exact le_rfl
    · obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
      rw [toPaper_edge, edgeOf_encE, sum_img]
      simp only [pushV_encV]
      exact hw1 e
    · refine (optimalWidth_eq H _ _ (fun X => ?_)).symm
      rw [modularValue_img]
      simp only [pushV_encV]

lemma primal_adj_iff (u v : V) :
    (toPaper H).primal.Adj (encV u) (encV v) ↔ (primal H).Adj u v := by
  constructor
  · rintro ⟨hne, i, hi, hu, hv⟩
    obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
    exact ⟨fun h => hne (by rw [h]), e.val, e.prop, (encV_mem_edge H u e).1 hu,
      (encV_mem_edge H v e).1 hv⟩
  · rintro ⟨hne, e, he, hu, hv⟩
    exact ⟨fun h => hne (encV_inj h), encE H ⟨e, he⟩, encE_mem_edges H _,
      (encV_mem_edge H u ⟨e, he⟩).2 hu, (encV_mem_edge H v ⟨e, he⟩).2 hv⟩

end SparseIncidenceHom.WidthComparison.Transfer

open Finset

noncomputable section

namespace SparseIncidenceHom.WidthComparison.Transfer

open Classical

variable {V : Type} [Fintype V] (H : FiniteHypergraph V)

lemma coverCost_eq (x : V → ℝ) :
    (toPaper H).coverCost (pushV x) = coverCost H x := by
  unfold Paper.Hypergraph.coverCost coverCost
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, ⟨hy0, hy⟩, rfl⟩
    refine ⟨fun e => y (encE H e), ⟨fun e => hy0 _ (encE_mem_edges H e), fun v => ?_⟩, ?_⟩
    · have := hy (encV v) (encV_mem_vertices H v)
      rw [pushV_encV, cover_sum] at this
      exact this
    · rw [toPaper_edges, sum_range_edges]
  · rintro ⟨y, ⟨hy0, hy⟩, rfl⟩
    refine ⟨pushE H y, ⟨fun i hi => ?_, fun n hn => ?_⟩, ?_⟩
    · obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
      rw [pushE_encE]; exact hy0 e
    · obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
      rw [pushV_encV, cover_sum]
      simp only [pushE_encE]
      exact hy v
    · rw [toPaper_edges, sum_range_edges]
      simp only [pushE_encE]

lemma paper_vertexDistance_congr (P : Paper.Hypergraph) {x z : ℕ → ℝ}
    (hxz : ∀ v ∈ P.vertices, x v = z v) {u v : ℕ} (hu : u ∈ P.vertices) :
    P.vertexDistance x u v = P.vertexDistance z u v := by
  unfold Paper.Hypergraph.vertexDistance
  congr 1
  ext r
  simp only [Set.mem_insert_iff, Set.mem_setOf_eq]
  refine or_congr Iff.rfl ?_
  refine exists_congr fun p => and_congr Iff.rfl ?_
  rw [Finset.sum_congr rfl (fun w hw => hxz w (P.walk_vertices p hu w (List.mem_toFinset.mp hw)))]

lemma paper_edgeDistance_congr (P : Paper.Hypergraph) {x z : ℕ → ℝ}
    (hxz : ∀ v ∈ P.vertices, x v = z v) {e f : ℕ} (he : e ∈ P.edges) :
    P.edgeDistance x e f = P.edgeDistance z e f := by
  unfold Paper.Hypergraph.edgeDistance
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun u => ?_
  constructor
  · rintro ⟨hu, v, hv, rfl⟩
    exact ⟨hu, v, hv, paper_vertexDistance_congr P hxz (P.edge_subset e he hu)⟩
  · rintro ⟨hu, v, hv, rfl⟩
    exact ⟨hu, v, hv, (paper_vertexDistance_congr P hxz (P.edge_subset e he hu)).symm⟩

lemma paper_FB_congr (P : Paper.Hypergraph) {γ x z : ℕ → ℝ} {θ : ℝ}
    (hxz : ∀ v ∈ P.vertices, x v = z v) :
    P.FractionalBalanced γ θ x ↔ P.FractionalBalanced γ θ z := by
  unfold Paper.Hypergraph.FractionalBalanced Paper.Hypergraph.UnitDemand
  have hs : ∀ e ∈ P.edges, ∑ f ∈ P.edges, γ f * P.edgeDistance x e f =
      ∑ f ∈ P.edges, γ f * P.edgeDistance z e f := fun e he =>
    Finset.sum_congr rfl (fun f _ => by rw [paper_edgeDistance_congr P hxz he])
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => hxz v hv ▸ h1 v hv, fun e he => ?_⟩
    rw [← hs e he]; exact h2 e he
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => (hxz v hv).symm ▸ h1 v hv, fun e he => ?_⟩
    rw [hs e he]; exact h2 e he

lemma paper_coverCost_congr (P : Paper.Hypergraph) {x z : ℕ → ℝ}
    (hxz : ∀ v ∈ P.vertices, x v = z v) : P.coverCost x = P.coverCost z := by
  unfold Paper.Hypergraph.coverCost Paper.Hypergraph.Cover
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun y => and_congr (and_congr Iff.rfl ?_) Iff.rfl
  exact forall₂_congr fun v hv => by rw [hxz v hv]

lemma pushV_pull_agree (x : ℕ → ℝ) :
    ∀ n ∈ (toPaper H).vertices, pushV (fun v : V => x (encV v)) n = x n := by
  intro n hn
  obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
  rw [pushV_encV]

lemma pull_walk {a b : ℕ} (q : (toPaper H).primal.Walk a b) : ∀ (u : V), encV u = a →
    ∃ (v : V) (p : (primal H).Walk u v), encV v = b ∧ p.support.map encV = q.support := by
  induction q with
  | nil => intro u hu; exact ⟨u, .nil, hu, by simp [hu]⟩
  | @cons a m b hadj q ih =>
      intro u hu
      have hmV : m ∈ (toPaper H).vertices := by
        obtain ⟨_, e, he, _, hm⟩ := hadj
        exact (toPaper H).edge_subset e he hm
      obtain ⟨w, rfl⟩ := exists_encV (mem_range.1 hmV)
      subst hu
      have hadj' : (primal H).Adj u w := (primal_adj_iff H u w).1 hadj
      obtain ⟨v, p, hv, hp⟩ := ih w rfl
      exact ⟨v, .cons hadj' p, hv, by simp [hp]⟩

lemma push_walk {u v : V} (p : (primal H).Walk u v) :
    ∃ q : (toPaper H).primal.Walk (encV u) (encV v), q.support = p.support.map encV := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons a m b hadj p ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨.cons ((primal_adj_iff H a m).2 hadj) q, by simp [hq]⟩

lemma truncatedVertexDistance_eq (x : V → ℝ) (u v : V) :
    (toPaper H).vertexDistance (pushV x) (encV u) (encV v) =
      truncatedVertexDistance H x u v := by
  unfold Paper.Hypergraph.vertexDistance truncatedVertexDistance
  congr 1
  rw [Set.insert_eq]
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨v', p, hv', hp⟩ := pull_walk H q u rfl
    obtain rfl := encV_inj hv'
    refine ⟨p, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      have := hq.support_nodup
      rw [← hp] at this
      exact this.of_map _
    · rw [List.sum_toFinset _ hq.support_nodup, ← hp, List.map_map, pathCost]
      congr 1
      apply List.map_congr_left
      intro z _
      simp [pushV_encV]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := push_walk H p
    have hnd : q.support.Nodup := by rw [hq]; exact hp.support_nodup.map encV_inj
    refine ⟨q, SimpleGraph.Walk.isPath_def _ |>.2 hnd, ?_⟩
    symm
    rw [List.sum_toFinset _ hnd, hq, List.map_map, pathCost]
    congr 1
    apply List.map_congr_left
    intro z _
    show pushV x (encV z) = x z
    rw [pushV_encV]

lemma edgeDistance_eq (x : V → ℝ) (e f : Edge H) :
    (toPaper H).edgeDistance (pushV x) (encE H e) (encE H f) = edgeDistance H x e f := by
  unfold Paper.Hypergraph.edgeDistance edgeDistance
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [toPaper_edge, edgeOf_encE] at ha hb
    obtain ⟨u, hu, rfl⟩ := mem_img.1 ha
    obtain ⟨v, hv, rfl⟩ := mem_img.1 hb
    exact ⟨u, v, hu, hv, (truncatedVertexDistance_eq H x u v)⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨encV u, (encV_mem_edge H u e).2 hu, encV v, (encV_mem_edge H v f).2 hv,
      (truncatedVertexDistance_eq H x u v).symm⟩

lemma totalEdgeWeight_eq (γ : Edge H → ℝ) :
    ∑ f ∈ (toPaper H).edges, pushE H γ f = totalEdgeWeight H γ := by
  rw [toPaper_edges, sum_range_edges, totalEdgeWeight]
  simp only [pushE_encE]

lemma fractionalSeparator_iff (γ : Edge H → ℝ) (θ : ℝ) (x : V → ℝ) :
    (toPaper H).FractionalBalanced (pushE H γ) θ (pushV x) ↔ IsFractionalSeparator H γ θ x := by
  unfold Paper.Hypergraph.FractionalBalanced Paper.Hypergraph.UnitDemand IsFractionalSeparator
  rw [totalEdgeWeight_eq]
  have hsum : ∀ e : Edge H, ∑ f ∈ (toPaper H).edges,
      pushE H γ f * (toPaper H).edgeDistance (pushV x) (encE H e) f =
      ∑ f : Edge H, γ f * edgeDistance H x e f := by
    intro e
    rw [toPaper_edges, sum_range_edges]
    simp only [pushE_encE, edgeDistance_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ?_, fun e => ?_⟩
    · have := h1 (encV v) (encV_mem_vertices H v)
      rwa [pushV_encV] at this
    · have := h2 (encE H e) (encE_mem_edges H e)
      rwa [hsum] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun n hn => ?_, fun i hi => ?_⟩
    · obtain ⟨v, rfl⟩ := exists_encV (mem_range.1 hn)
      rw [pushV_encV]; exact h1 v
    · obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
      rw [hsum]; exact h2 e

lemma edgeWeight_iff (γ : Edge H → ℝ) :
    (toPaper H).EdgeWeight (pushE H γ) ↔ IsEdgeWeight H γ := by
  unfold Paper.Hypergraph.EdgeWeight IsEdgeWeight
  rw [totalEdgeWeight_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => ?_, ?_⟩
    · have := h1 (encE H e) (encE_mem_edges H e)
      rwa [pushE_encE] at this
    · by_contra hcon
      push Not at hcon
      have : totalEdgeWeight H γ = 0 := by
        unfold totalEdgeWeight; exact Finset.sum_eq_zero fun e _ => hcon e
      linarith
  · rintro ⟨h1, e0, he0⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
      rw [pushE_encE]; exact h1 e
    · unfold totalEdgeWeight
      have hpos : 0 < γ e0 := lt_of_le_of_ne (h1 e0).1 (Ne.symm he0)
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun e _ => (h1 e).1) (mem_univ e0))

lemma separatorOptimum_eq (γ : Edge H → ℝ) (θ : ℝ) :
    (toPaper H).beta θ (pushE H γ) = separatorOptimum H γ θ := by
  unfold Paper.Hypergraph.beta separatorOptimum fractionalSeparators
  congr 1
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun v => x (encV v), ?_, ?_⟩
    · rw [← fractionalSeparator_iff]
      exact (paper_FB_congr _ (pushV_pull_agree H x)).2 hx
    · rw [← coverCost_eq]
      exact paper_coverCost_congr _ (pushV_pull_agree H x)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨pushV x, (fractionalSeparator_iff H γ θ x).2 hx, (coverCost_eq H x).symm⟩

end SparseIncidenceHom.WidthComparison.Transfer

namespace SparseIncidenceHom.WidthComparison.Transfer

open Classical

lemma modularCost_nonneg {V : Type} [Fintype V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (X : Set V) :
    0 ≤ modularCost w X := by
  unfold modularCost
  exact Finset.sum_nonneg fun v _ => by split_ifs; exacts [hw v, le_rfl]

lemma sum_subtype_ext {V : Type} [Fintype V] (W : Set V) [Fintype W] (g : V → ℝ)
    (hg : ∀ v, v ∉ W → g v = 0) : ∑ u : W, g u.val = ∑ v : V, g v := by
  rw [← Finset.sum_subtype (univ.filter (· ∈ W)) (by simp) g]
  exact Finset.sum_filter_of_ne fun v _ hv => by
    by_contra h; exact hv (hg v h)

def extendW {V : Type} (W : Set V) (w : W → ℝ) (v : V) : ℝ :=
  if h : v ∈ W then w ⟨v, h⟩ else 0

lemma modularCost_extend {V : Type} [Fintype V] (W : Set V) [Fintype W] (w : W → ℝ)
    (X : Set V) : modularCost (extendW W w) X = modularCost w {u : W | u.val ∈ X} := by
  unfold modularCost
  rw [← sum_subtype_ext W (fun v => if v ∈ X then extendW W w v else 0)]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Set.mem_setOf_eq, extendW, dif_pos u.2]
  · intro v hv; simp [extendW, hv]

def restrictDec {V : Type} [Fintype V] (H : FiniteHypergraph V) (W : Set V) {n : ℕ}
    (D : TreeDecomposition H n) : TreeDecomposition (induced H W) n where
  tree := D.tree
  isTree := D.isTree
  bag t := {u : W | u.val ∈ D.bag t}
  edge_covered := by
    intro f
    obtain ⟨-, e, he, hf⟩ := f.prop
    obtain ⟨t, ht⟩ := D.edge_covered ⟨e, he⟩
    refine ⟨t, fun u hu => ?_⟩
    rw [hf] at hu
    exact ht hu
  vertex_covered := fun u => D.vertex_covered u.val
  vertex_connected := fun u s t hs ht => D.vertex_connected u.val s t hs ht

lemma optimalWidth_nonneg_bdd {V : Type} [Fintype V] (H : FiniteHypergraph V)
    (b : Set V → ℝ) (hb : ∀ X, 0 ≤ b X) :
    BddBelow {c | ∃ (n : ℕ) (D : TreeDecomposition H n), c = decompositionWidth D b} := by
  refine ⟨0, ?_⟩
  rintro c ⟨n, D, rfl⟩
  exact le_csSup_of_le (Set.finite_range _).bddAbove ⟨0, rfl⟩ (hb _)

lemma adw_induced_le {V : Type} [Fintype V] (H : FiniteHypergraph V) (W : Set V) [Fintype W] :
    adaptiveWidth (induced H W) ≤ adaptiveWidth H := by
  rw [← adw_eq H]
  unfold adaptiveWidth
  refine csSup_le ⟨_, 0, ⟨fun _ => le_rfl, fun e => by simp⟩, rfl⟩ ?_
  rintro c ⟨w, ⟨hw0, hw1⟩, rfl⟩
  set w' := extendW W w
  have hw'0 : ∀ v, 0 ≤ w' v := fun v => by
    simp only [w', extendW]; split_ifs; exacts [hw0 _, le_rfl]
  have hmod : IsModularWeight H w' := by
    refine ⟨hw'0, fun e => ?_⟩
    show modularCost w' e.val ≤ 1
    rw [modularCost_extend]
    by_cases hne : ({u : W | u.val ∈ e.val} : Set W).Nonempty
    · have hf : ({u : W | u.val ∈ e.val} : Set W) ∈ (induced H W).graph.edgeSet :=
        ⟨hne, e.val, e.prop, rfl⟩
      exact hw1 ⟨_, hf⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      unfold modularCost
      simp
  have hstep1 : optimalWidth (induced H W) (modularCost w) ≤ optimalWidth H (modularCost w') := by
    refine le_csInf ⟨_, 0, ofPaperDec H (toPaper H).oneBag, rfl⟩ ?_
    rintro c ⟨n, D, rfl⟩
    refine (csInf_le (optimalWidth_nonneg_bdd _ _ (modularCost_nonneg hw0))
      ⟨n, restrictDec H W D, rfl⟩).trans (le_of_eq ?_)
    unfold decompositionWidth
    congr 1
    ext c
    simp only [Set.mem_range]
    refine exists_congr fun t => ?_
    rw [modularCost_extend]
    rfl
  have hstep2 : optimalWidth H (modularCost w') ≤ (toPaper H).adw := by
    have hP : (toPaper H).ModularWeight (pushV w') := by
      refine ⟨fun n => ?_, fun i hi => ?_⟩
      · unfold pushV; split_ifs
        · exact hw'0 _
        · exact le_rfl
      · obtain ⟨e, rfl⟩ := exists_encE H (mem_range.1 hi)
        rw [toPaper_edge, edgeOf_encE, sum_img]
        simp only [pushV_encV]
        exact hmod.2 e
    rw [← optimalWidth_eq H (Paper.Hypergraph.modularValue (pushV w')) (modularCost w')
      (fun X => by rw [modularValue_img]; simp only [pushV_encV])]
    exact (toPaper H).optimal_modular_le_adw hP
  exact hstep1.trans hstep2

theorem ms_fractional_separator_cost_le_adaptive_width {V : Type} [Fintype V]
    (H : FiniteHypergraph V) :
    hereditarySeparatorCost H (1 / 2) ≤ adaptiveWidth H := by
  unfold hereditarySeparatorCost
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro c (hc | ⟨W, γ, hγ, rfl⟩)
  · rw [Set.mem_singleton_iff] at hc
    rw [hc, ← adw_eq]
    exact (toPaper H).elementary_width_bounds.1
  · rw [← separatorOptimum_eq]
    refine (((toPaper _).beta_le_adw ((edgeWeight_iff _ γ).2 hγ) (by norm_num)).trans
      (le_of_eq (adw_eq _))).trans ?_
    exact adw_induced_le H _

end SparseIncidenceHom.WidthComparison.Transfer

open SparseIncidenceHom.WidthComparison in
theorem solution {V : Type} [Fintype V]
    (H : FiniteHypergraph V) :
    hereditarySeparatorCost H (1 / 2) ≤ adaptiveWidth H := by
  apply SparseIncidenceHom.WidthComparison.Transfer.ms_fractional_separator_cost_le_adaptive_width <;> assumption
