-- Prove2me | solution 1 for SignFreeOracle.Separation.lemma_3_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:19:23.852766+00:00
-- url     : https://prove2.me/submissions/efc061e9-924d-486b-b152-155bdc4bbef9

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family
import Definitions.hex_94.hex_2d.Def_SignFreeOracle_Separation_MA
import Theorems.hex_c9.hex_54.Thm_SignFreeOracle_Separation_lemma_2_6
import Theorems.hex_38.hex_14.Thm_SignFreeOracle_Separation_lemma_2_8

set_option autoImplicit false

namespace SignFreeOracle.Separation.SPECB

open SignFreeOracle.Separation

variable {V : Type}

theorem path_unique_of_girth (B : SimpleGraph V) (g : ℝ) (hgir : GirthAtLeast B g)
    {x y : V} (p p' : B.Walk x y) (hp : p.IsPath) (hp' : p'.IsPath)
    (hlen : ((p.length + p'.length : ℕ) : ℝ) < g) : p = p' := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet {e | e ∈ p.edges ∨ e ∈ p'.edges}
  have hB : ∀ e, e ∈ H.edgeSet → e ∈ B.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    rcases he.1 with h | h
    · exact p.edges_subset_edgeSet h
    · exact p'.edges_subset_edgeSet h
  have hpH : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inl he, B.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
  have hpH' : ∀ e ∈ p'.edges, e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inr he, B.not_isDiag_of_mem_edgeSet (p'.edges_subset_edgeSet he)⟩
  by_cases hac : H.IsAcyclic
  · have hs := SimpleGraph.isAcyclic_iff_subsingleton_path.mp hac x y
    have heq : (⟨p.transfer H hpH, hp.transfer hpH⟩ : H.Path x y) =
        ⟨p'.transfer H hpH', hp'.transfer hpH'⟩ := hs.elim _ _
    have h2 : p.transfer H hpH = p'.transfer H hpH' := congrArg Subtype.val heq
    have h3 := congrArg (fun q => q.transfer B (fun e he => hB e (q.edges_subset_edgeSet he))) h2
    simp only [SimpleGraph.Walk.transfer_transfer] at h3
    rwa [SimpleGraph.Walk.transfer_self, SimpleGraph.Walk.transfer_self] at h3
  · exfalso
    unfold SimpleGraph.IsAcyclic at hac
    push Not at hac
    obtain ⟨v, c, hc⟩ := hac
    have hcB : ∀ e ∈ c.edges, e ∈ B.edgeSet := fun e he => hB e (c.edges_subset_edgeSet he)
    have hg := hgir v (c.transfer B hcB) (hc.transfer hcB)
    rw [SimpleGraph.Walk.length_transfer] at hg
    have hsub : c.edges ⊆ p.edges ++ p'.edges := by
      intro e he
      have := c.edges_subset_edgeSet he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at this
      rcases this.1 with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h
    have hle : c.length ≤ p.length + p'.length := by
      have := (hc.edges_nodup.subperm hsub).length_le
      simpa [SimpleGraph.Walk.length_edges] using this
    have : ((c.length : ℕ) : ℝ) ≤ ((p.length + p'.length : ℕ) : ℝ) := by exact_mod_cast hle
    linarith

theorem merge_isPath (B : SimpleGraph V) (g : ℝ) (hgir : GirthAtLeast B g)
    {v a b : V} (P1 : B.Walk v a) (P2 : B.Walk v b) (h1 : P1.IsPath) (h2 : P2.IsPath)
    (hne : P1.getVert 1 ≠ P2.getVert 1)
    (hlen : ((P1.length + P2.length : ℕ) : ℝ) < g) : (P1.reverse.append P2).IsPath := by
  classical
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
    SimpleGraph.Walk.support_reverse, List.nodup_append]
  have h2nd := h2.support_nodup
  rw [← SimpleGraph.Walk.cons_tail_support] at h2nd
  refine ⟨List.nodup_reverse.mpr h1.support_nodup, (List.nodup_cons.mp h2nd).2, ?_⟩
  intro z hz1 z' hz2 hzz
  subst hzz
  rw [List.mem_reverse] at hz1
  have hzv : z ≠ v := by
    rintro rfl; exact (List.nodup_cons.mp h2nd).1 hz2
  have hz2' : z ∈ P2.support := List.mem_of_mem_tail hz2
  have T1p := h1.takeUntil hz1
  have T2p := h2.takeUntil hz2'
  have hl1 := P1.length_takeUntil_le_length hz1
  have hl2 := P2.length_takeUntil_le_length hz2'
  have heq := path_unique_of_girth B g hgir (P1.takeUntil z hz1) (P2.takeUntil z hz2') T1p T2p
    (by
      have : ((P1.takeUntil z hz1).length + (P2.takeUntil z hz2').length : ℕ) ≤
        P1.length + P2.length := by omega
      have : (((P1.takeUntil z hz1).length + (P2.takeUntil z hz2').length : ℕ) : ℝ) ≤
        ((P1.length + P2.length : ℕ) : ℝ) := by exact_mod_cast this
      linarith)
  have hpos1 : 1 ≤ (P1.takeUntil z hz1).length := by
    by_contra h
    push Not at h
    have := SimpleGraph.Walk.eq_of_length_eq_zero (p := P1.takeUntil z hz1) (by omega)
    exact hzv this.symm
  have hpos2 : 1 ≤ (P2.takeUntil z hz2').length := by
    by_contra h
    push Not at h
    have := SimpleGraph.Walk.eq_of_length_eq_zero (p := P2.takeUntil z hz2') (by omega)
    exact hzv this.symm
  apply hne
  rw [← SimpleGraph.Walk.getVert_takeUntil hz1 hpos1, ← SimpleGraph.Walk.getVert_takeUntil hz2' hpos2,
    heq]

theorem closed_of_path (B : SimpleGraph V) (r : ℕ) (S : Set V) (hS : PathClosed B r S)
    {a b : V} (q : B.Walk a b) (hq : q.IsPath) (ha : a ∈ S) (hb : b ∈ S)
    (hl2 : 2 ≤ q.length) (hlr : q.length ≤ r) {v : V} (hv : v ∈ q.support)
    (hva : v ≠ a) (hvb : v ≠ b) : v ∈ S := by
  have hab : a ≠ b := by
    rintro rfl
    rw [SimpleGraph.Walk.isPath_iff_eq_nil] at hq
    subst hq; simp at hl2
  have htne : q.support.tail ≠ [] := by
    intro h
    have := q.length_support
    have h2 : q.support = a :: q.support.tail := (SimpleGraph.Walk.cons_tail_support q).symm
    rw [h] at h2
    rw [h2] at this
    simp only [List.length_cons, List.length_nil] at this; omega
  have hsupp : q.support = a :: (q.support.tail.dropLast ++ [b]) := by
    conv_lhs => rw [← SimpleGraph.Walk.cons_tail_support q]
    congr 1
    have hl : q.support.tail.getLast htne = b := by
      rw [List.getLast_tail]; exact SimpleGraph.Walk.getLast_support q
    conv_lhs => rw [← List.dropLast_append_getLast htne, hl]
  have hlen : q.support.tail.dropLast.length = q.length - 1 := by
    simp [SimpleGraph.Walk.length_support]
  have hnd := hq.support_nodup
  have hch := q.isChain_adj_support
  generalize q.support.tail.dropLast = ins at hsupp hlen
  rw [hsupp] at hnd hch hv
  apply hS a b _ ha hb hab (by omega) (by omega) hnd hch
  simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hv
  rcases hv with h | h | h
  · exact absurd h hva
  · exact h
  · exact absurd h hvb

noncomputable def setDist (B : SimpleGraph V) (S : Set V) (y : V) : ℕ∞ := ⨅ s : S, B.edist s y

theorem setDist_le_walk (B : SimpleGraph V) (S : Set V) {x s : V} (hs : s ∈ S)
    (Q : B.Walk x s) : setDist B S x ≤ Q.length := by
  unfold setDist
  refine iInf_le_of_le ⟨s, hs⟩ ?_
  rw [SimpleGraph.edist_comm]
  exact SimpleGraph.edist_le Q

theorem setDist_support (B : SimpleGraph V) (S : Set V) {z s : V} (hs : s ∈ S)
    (Q : B.Walk z s) {x : V} (hx : x ∈ Q.support) (hxz : x ≠ z) :
    setDist B S x + 1 ≤ Q.length := by
  classical
  have hsp := congrArg SimpleGraph.Walk.length (Q.take_spec hx)
  rw [SimpleGraph.Walk.length_append] at hsp
  have hpos : 1 ≤ (Q.takeUntil x hx).length := by
    by_contra h
    push Not at h
    have := SimpleGraph.Walk.eq_of_length_eq_zero (p := Q.takeUntil x hx) (by omega)
    exact hxz this.symm
  have h1 := setDist_le_walk B S hs (Q.dropUntil x hx)
  have h2 : ((Q.dropUntil x hx).length : ℕ∞) + 1 ≤ Q.length := by
    have : (Q.dropUntil x hx).length + 1 ≤ Q.length := by omega
    exact_mod_cast this
  calc setDist B S x + 1 ≤ ((Q.dropUntil x hx).length : ℕ∞) + 1 := by gcongr
    _ ≤ _ := h2

theorem setDist_support_le (B : SimpleGraph V) (S : Set V) {z s : V} (hs : s ∈ S)
    (Q : B.Walk z s) {x : V} (hx : x ∈ Q.support) : setDist B S x ≤ Q.length := by
  classical
  have hsp := congrArg SimpleGraph.Walk.length (Q.take_spec hx)
  rw [SimpleGraph.Walk.length_append] at hsp
  have h1 := setDist_le_walk B S hs (Q.dropUntil x hx)
  calc setDist B S x ≤ ((Q.dropUntil x hx).length : ℕ∞) := h1
    _ ≤ _ := by exact_mod_cast (by omega : (Q.dropUntil x hx).length ≤ Q.length)

theorem shortest_walk (B : SimpleGraph V) (S : Set V) (y : V) (d : ℕ)
    (hd : setDist B S y = d) : ∃ s ∈ S, ∃ P : B.Walk y s, P.IsPath ∧ P.length = d := by
  unfold setDist at hd
  have hne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [iInf_of_empty] at hd
    exact ENat.top_ne_natCast d hd
  obtain ⟨⟨s, hs⟩, hs'⟩ := ciInf_mem (fun s : S => B.edist s y)
  simp only at hs'
  rw [hd] at hs'
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hs'
  refine ⟨s, hs, p.reverse, ?_, by simp [hp]⟩
  apply SimpleGraph.Walk.isPath_of_length_eq_dist
  rw [SimpleGraph.Walk.length_reverse, hp, SimpleGraph.dist, SimpleGraph.edist_comm, hs']
  rfl

theorem setDist_mem (B : SimpleGraph V) (S : Set V) {s : V} (hs : s ∈ S) : setDist B S s = 0 := by
  unfold setDist
  apply le_antisymm _ (by simp)
  exact iInf_le_of_le ⟨s, hs⟩ (by simp)

theorem no_level_edge (B : SimpleGraph V) (g : ℝ) (hgir : GirthAtLeast B g) (r : ℕ)
    (S : Set V) (hS : PathClosed B r S) {v w : V} (hvw : B.Adj v w) (d : ℕ) (hd1 : 1 ≤ d)
    (hv : setDist B S v = d) (hw : setDist B S w = d) (hr : 2 * d + 1 ≤ r)
    (hg : ((2 * d + 1 : ℕ) : ℝ) < g) : False := by
  obtain ⟨s, hs, P1, hP1, hl1⟩ := shortest_walk B S v d hv
  obtain ⟨s', hs', Q, hQ, hlQ⟩ := shortest_walk B S w d hw
  have hvQ : v ∉ Q.support := by
    intro h
    have := setDist_support B S hs' Q h hvw.ne
    rw [hv, hlQ] at this
    exact absurd (by exact_mod_cast this : d + 1 ≤ d) (by omega)
  have hP2 : (SimpleGraph.Walk.cons hvw Q).IsPath := hQ.cons hvQ
  have hne : P1.getVert 1 ≠ (SimpleGraph.Walk.cons hvw Q).getVert 1 := by
    simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
    intro h
    have hmem : w ∈ P1.support := h ▸ P1.getVert_mem_support 1
    have := setDist_support B S hs P1 hmem hvw.ne.symm
    rw [hw, hl1] at this
    exact absurd (by exact_mod_cast this : d + 1 ≤ d) (by omega)
  have hlen : P1.length + (SimpleGraph.Walk.cons hvw Q).length = 2 * d + 1 := by
    simp [hl1, hlQ]; ring
  have hq := merge_isPath B g hgir P1 _ hP1 hP2 hne (by rw [hlen]; exact hg)
  have hvS : v ∉ S := by
    intro h; rw [setDist_mem B S h] at hv
    exact absurd (by exact_mod_cast hv : (0 : ℕ) = d) (by omega)
  have hsv : v ≠ s := fun h => hvS (h ▸ hs)
  have hsv' : v ≠ s' := fun h => hvS (h ▸ hs')
  apply hvS
  refine closed_of_path B r S hS _ hq hs hs' ?_ ?_ ?_ hsv hsv'
  · simp [hl1, hlQ]; omega
  · simp [hl1, hlQ]; omega
  · simp [SimpleGraph.Walk.support_append]

theorem no_two_down (B : SimpleGraph V) (g : ℝ) (hgir : GirthAtLeast B g) (r : ℕ)
    (S : Set V) (hS : PathClosed B r S) {v w1 w2 : V} (h1 : B.Adj v w1) (h2 : B.Adj v w2)
    (hne : w1 ≠ w2) (d : ℕ)
    (hv : setDist B S v = (d + 1 : ℕ)) (hw1 : setDist B S w1 = d) (hw2 : setDist B S w2 = d)
    (hr : 2 * d + 2 ≤ r) (hg : ((2 * d + 2 : ℕ) : ℝ) < g) : False := by
  obtain ⟨s1, hs1, Q1, hQ1, hl1⟩ := shortest_walk B S w1 d hw1
  obtain ⟨s2, hs2, Q2, hQ2, hl2⟩ := shortest_walk B S w2 d hw2
  have hvQ : ∀ {w s : V} (Q : B.Walk w s), s ∈ S → Q.length = d → v ∉ Q.support := by
    intro w s Q hs hl h
    have := setDist_support_le B S hs Q h
    rw [hv, hl] at this
    exact absurd (by exact_mod_cast this : d + 1 ≤ d) (by omega)
  have hP1 : (SimpleGraph.Walk.cons h1 Q1).IsPath := hQ1.cons (hvQ Q1 hs1 hl1)
  have hP2 : (SimpleGraph.Walk.cons h2 Q2).IsPath := hQ2.cons (hvQ Q2 hs2 hl2)
  have hne' : (SimpleGraph.Walk.cons h1 Q1).getVert 1 ≠ (SimpleGraph.Walk.cons h2 Q2).getVert 1 := by
    simpa only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] using hne
  have hlen : (SimpleGraph.Walk.cons h1 Q1).length + (SimpleGraph.Walk.cons h2 Q2).length =
      2 * d + 2 := by
    simp [hl1, hl2]; ring
  have hq := merge_isPath B g hgir _ _ hP1 hP2 hne' (by rw [hlen]; exact hg)
  have hvS : v ∉ S := by
    intro h; rw [setDist_mem B S h] at hv
    exact absurd (by exact_mod_cast hv : (0 : ℕ) = d + 1) (by omega)
  have hsv : v ≠ s1 := fun h => hvS (h ▸ hs1)
  have hsv' : v ≠ s2 := fun h => hvS (h ▸ hs2)
  apply hvS
  refine closed_of_path B r S hS _ hq hs1 hs2 ?_ ?_ ?_ hsv hsv'
  · simp [hl1, hl2]; omega
  · simp [hl1, hl2]; omega
  · simp [SimpleGraph.Walk.support_append]

theorem gen_deg {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) (C : Set W)
    (h : W → ℕ)
    (hC : ∀ S : Finset W, S.Nonempty → (∀ v ∈ S, v ∈ C) →
      ∃ v ∈ S, Nat.card {u : W // u ∈ S ∧ K.Adj v u} ≤ 2)
    (h0 : ∀ v ∈ C, h v = 0)
    (hne : ∀ v, v ∉ C → ∀ w, K.Adj v w → h w ≠ h v)
    (huniq : ∀ v, v ∉ C → ∀ w w', K.Adj v w → K.Adj v w' → h w < h v → h w' < h v → w = w') :
    Degenerate K 2 := by
  classical
  intro S hS
  by_cases hSC : ∀ v ∈ S, v ∈ C
  · exact hC S hS hSC
  push Not at hSC
  obtain ⟨v0, hv0S, hv0C⟩ := hSC
  have hT : (S.filter (fun v => v ∉ C)).Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨hv0S, hv0C⟩⟩
  obtain ⟨v, hvT, hvmax⟩ := Finset.exists_max_image _ h hT
  obtain ⟨hvS, hvC⟩ := Finset.mem_filter.mp hvT
  refine ⟨v, hvS, ?_⟩
  have hlt : ∀ u, u ∈ S → K.Adj v u → h u < h v := by
    intro u huS hadj
    have hneq := hne v hvC u hadj
    by_cases huC : u ∈ C
    · rw [h0 u huC] at hneq ⊢; omega
    · have := hvmax u (Finset.mem_filter.mpr ⟨huS, huC⟩); omega
  have hsub : Subsingleton {u : W // u ∈ S ∧ K.Adj v u} := by
    constructor
    rintro ⟨a, haS, ha⟩ ⟨b, hbS, hb⟩
    exact Subtype.ext (huniq v hvC a b ha hb (hlt a haS ha) (hlt b hbS hb))
  have := Finite.card_le_one_iff_subsingleton.mpr hsub
  omega

def WF (t : TreeShape) : Prop :=
  1 ≤ t.size ∧ (∀ e ∈ t.edges, e.1 < e.2 ∧ e.2 < t.size) ∧
    (∀ e ∈ t.edges, ∀ e' ∈ t.edges, e.2 = e'.2 → e.1 = e'.1)

theorem placeChildren_wf : ∀ (ts : List TreeShape) (offset : ℕ), (∀ t ∈ ts, WF t) → 1 ≤ offset →
    (∀ e ∈ (placeChildren offset ts).1, e.1 < e.2 ∧ offset ≤ e.2 ∧
      e.2 < offset + (ts.map TreeShape.size).sum) ∧
    (∀ e ∈ (placeChildren offset ts).1, ∀ e' ∈ (placeChildren offset ts).1,
      e.2 = e'.2 → e.1 = e'.1) := by
  intro ts
  induction ts with
  | nil => intro offset _ _; simp [placeChildren]
  | cons t ts ih =>
    intro offset hwf hoff
    have ht : WF t := hwf t (by simp)
    obtain ⟨ih1, ih2⟩ := ih (offset + t.size) (fun t' ht' => hwf t' (by simp [ht'])) (by omega)
    obtain ⟨hs, he, hu⟩ := ht
    simp only [placeChildren, List.map_cons, List.sum_cons]
    have hcls : ∀ e ∈ ((0, offset) :: (t.edges.map fun e => (offset + e.1, offset + e.2)) ++
        (placeChildren (offset + t.size) ts).1),
        e = (0, offset) ∨ (∃ f ∈ t.edges, e = (offset + f.1, offset + f.2)) ∨
          e ∈ (placeChildren (offset + t.size) ts).1 := by
      intro e he'
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he'
      rcases he' with h | ⟨f, hf, rfl⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
      · exact Or.inr (Or.inr h)
    constructor
    · intro e he'
      rcases hcls e he' with rfl | ⟨f, hf, rfl⟩ | h
      · simp; omega
      · have := he f hf; simp; omega
      · have := ih1 e h; omega
    · intro e he' e' he'' heq
      rcases hcls e he' with rfl | ⟨f, hf, rfl⟩ | h <;>
        rcases hcls e' he'' with rfl | ⟨f', hf', rfl⟩ | h'
      · rfl
      · have := he f' hf'; simp at heq; omega
      · have := ih1 e' h'; simp at heq; omega
      · have := he f hf; simp at heq; omega
      · simp only [add_right_inj] at heq ⊢
        exact hu f hf f' hf' heq
      · have := he f hf; have := ih1 e' h'; simp at heq; omega
      · have := ih1 e h; simp at heq; omega
      · have := he f' hf'; have := ih1 e h; simp at heq; omega
      · exact ih2 e h e' h' heq

theorem treeNode_wf (m : Bool) (cs : List TreeShape) (hcs : ∀ t ∈ cs, WF t) :
    WF (treeNode m cs) := by
  obtain ⟨h1, h2⟩ := placeChildren_wf cs 1 hcs le_rfl
  refine ⟨by simp [treeNode], ?_, ?_⟩
  · intro e he
    have := h1 e he
    simp only [treeNode] at this ⊢
    omega
  · exact h2

theorem perfectDecorated_wf (b : ℕ) (att : List TreeShape) (hatt : ∀ t ∈ att, WF t) :
    ∀ d, WF (perfectDecorated b att d) := by
  intro d
  induction d with
  | zero => exact treeNode_wf _ _ (by simp)
  | succ d ih =>
    apply treeNode_wf
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · rw [List.eq_of_mem_replicate h]; exact ih
    · exact hatt t h

theorem treeList_wf (n : ℕ) : ∀ k, ∀ t ∈ treeList n k, WF t := by
  intro k
  induction k with
  | zero => simp [treeList]
  | succ k ih =>
    intro t ht
    simp only [treeList, List.mem_append, List.mem_singleton] at ht
    rcases ht with h | rfl
    · exact ih t h
    · apply perfectDecorated_wf
      intro t' ht'
      simp only [List.mem_flatMap] at ht'
      obtain ⟨t0, ht0, ht'⟩ := ht'
      rw [List.eq_of_mem_replicate ht']
      exact ih t0 ht0

theorem baseForest_wf (n : ℕ) : ∀ t ∈ baseForest n, WF t := by
  intro t ht
  simp only [baseForest, List.mem_flatMap] at ht
  obtain ⟨t0, ht0, ht⟩ := ht
  rw [List.eq_of_mem_replicate ht]
  exact treeList_wf n _ t0 ht0

theorem placed_facts (n : ℕ) :
    (∀ e ∈ (placeChildren 1 (baseForest n)).1, e.1 < e.2 ∧ 1 ≤ e.2 ∧ e.2 ≤ forestSize n) ∧
    (∀ e ∈ (placeChildren 1 (baseForest n)).1, ∀ e' ∈ (placeChildren 1 (baseForest n)).1,
      e.2 = e'.2 → e.1 = e'.1) := by
  obtain ⟨h1, h2⟩ := placeChildren_wf (baseForest n) 1 (baseForest_wf n) le_rfl
  refine ⟨fun e he => ?_, h2⟩
  have := h1 e he
  unfold forestSize
  omega

theorem dec_mem {n NB x y : ℕ} (h : (x, y) ∈ decorationEdges n NB) :
    ∃ u < NB, ∃ e ∈ (placeChildren 1 (baseForest n)).1,
      x = (if e.1 = 0 then u else NB + u * forestSize n + e.1 - 1) ∧
      y = (if e.2 = 0 then u else NB + u * forestSize n + e.2 - 1) := by
  unfold decorationEdges at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨u, hu, e, he, hx, hy⟩ := h
  exact ⟨u, hu, e, he, hx.symm, hy.symm⟩

theorem dec_struct {n NB x y : ℕ} (h : (x, y) ∈ decorationEdges n NB) :
    0 < forestSize n ∧ NB ≤ y ∧ (y - NB) / forestSize n < NB ∧
      (x = (y - NB) / forestSize n ∨
        (NB ≤ x ∧ (x - NB) / forestSize n = (y - NB) / forestSize n ∧ x < y)) := by
  obtain ⟨u, hu, e, he, rfl, rfl⟩ := dec_mem h
  obtain ⟨h1, h2, h3⟩ := (placed_facts n).1 e he
  set fs := forestSize n
  have hfs : 0 < fs := by omega
  have hy0 : e.2 ≠ 0 := by omega
  simp only [hy0, if_false]
  have hyd : (NB + u * fs + e.2 - 1 - NB) / fs = u := by
    rw [show NB + u * fs + e.2 - 1 - NB = (e.2 - 1) + fs * u by
      rw [mul_comm]; omega]
    rw [Nat.add_mul_div_left _ _ hfs, Nat.div_eq_of_lt (by omega)]
    simp
  refine ⟨hfs, by omega, by rw [hyd]; exact hu, ?_⟩
  rw [hyd]
  by_cases hx0 : e.1 = 0
  · left; simp [hx0]
  · right
    simp only [hx0, if_false]
    refine ⟨by omega, ?_, by omega⟩
    rw [show NB + u * fs + e.1 - 1 - NB = (e.1 - 1) + fs * u by
      rw [mul_comm]; omega]
    rw [Nat.add_mul_div_left _ _ hfs, Nat.div_eq_of_lt (by omega)]
    simp

theorem dec_unique {n NB x x' y : ℕ} (h : (x, y) ∈ decorationEdges n NB)
    (h' : (x', y) ∈ decorationEdges n NB) : x = x' := by
  obtain ⟨u, hu, e, he, rfl, hy⟩ := dec_mem h
  obtain ⟨u', hu', e', he', rfl, hy'⟩ := dec_mem h'
  obtain ⟨h1, h2, h3⟩ := (placed_facts n).1 e he
  obtain ⟨h1', h2', h3'⟩ := (placed_facts n).1 e' he'
  set fs := forestSize n
  have hy0 : e.2 ≠ 0 := by omega
  have hy0' : e'.2 ≠ 0 := by omega
  simp only [hy0, hy0', if_false] at hy hy'
  rw [hy] at hy'
  have huu : u = u' := by
    have key : ∀ a b : ℕ, a < NB → b < NB → ∀ i j : ℕ, i < fs → j < fs →
        a * fs + i = b * fs + j → a = b := by
      intro a b _ _ i j hi hj hab
      have h1 := congrArg (· / fs) hab
      rw [mul_comm a, mul_comm b, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj] at h1
      simpa using h1
    exact key u u' hu hu' (e.2 - 1) (e'.2 - 1) (by omega) (by omega) (by omega)
  subst huu
  have hee : e.2 = e'.2 := by omega
  have := (placed_facts n).2 e he e' he' hee
  rw [this]

theorem asym_A (N m L t : ℝ) (hm2 : m ^ 2 = N) (hL1 : 1 ≤ L) (hLm : 26 * L ≤ m)
    (hm100 : 100 ≤ m) (ht1 : 1 ≤ t) (htm : Real.logb 2 t ≤ m) (hLN : L = Real.logb 2 N) :
    4 * (20 * N ^ 2 * L + 3) * Real.logb 2 (2 * (20 * N ^ 2 * L + 3) * t) + 4 ≤
      100 * N ^ 2 * m * L := by
  have hN : 100 ≤ N := by nlinarith
  have hmN : m ≤ N := by nlinarith
  have hLN' : L ≤ N := by linarith
  set r := 20 * N ^ 2 * L + 3 with hr
  have hrpos : 0 < r := by positivity
  have h2r : 2 * r ≤ 64 * N ^ 3 := by
    have : 3 ≤ N ^ 2 * L := by nlinarith
    have : N ^ 2 * L ≤ N ^ 2 * N := by
      apply mul_le_mul_of_nonneg_left hLN' (by positivity)
    nlinarith
  have hlog2r : Real.logb 2 (2 * r) ≤ 6 + 3 * L := by
    calc Real.logb 2 (2 * r) ≤ Real.logb 2 (64 * N ^ 3) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h2r
      _ = 6 + 3 * L := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, hLN,
            show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow]
          simp
  have hlog : Real.logb 2 (2 * r * t) ≤ 6 + 3 * L + m := by
    rw [Real.logb_mul (by positivity) (by positivity)]
    linarith
  have h1 : 4 * r * Real.logb 2 (2 * r * t) ≤ 4 * r * (6 + 3 * L + m) := by
    apply mul_le_mul_of_nonneg_left hlog (by positivity)
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hA : 0 ≤ N ^ 2 * L := by positivity
  have k1 : N ^ 2 * L * (26 * L) ≤ N ^ 2 * L * m := mul_le_mul_of_nonneg_left hLm hA
  have k2 : N ^ 2 * L * 100 ≤ N ^ 2 * L * m := mul_le_mul_of_nonneg_left hm100 hA
  have k3 : L ≤ N ^ 2 * L := by nlinarith
  have k4 : m ≤ N ^ 2 * L := by nlinarith
  have k5 : 1 ≤ N ^ 2 * L := by nlinarith
  rw [hr] at h1 ⊢
  nlinarith

theorem asym_B (N m L : ℝ) (hm2 : m ^ 2 = N) (hL1 : 1 ≤ L) (hm2' : 2 ≤ m) :
    4 * (20 * N ^ 2 * L + 3) + 2 * m + 3 ≤ 100 * N ^ 2 * m * L := by
  have hN : 4 ≤ N := by nlinarith
  have hmN : m ≤ N := by nlinarith
  have hN2 : m ≤ N ^ 2 := by nlinarith
  have hA : 0 ≤ N ^ 2 * L := by positivity
  have k2 : N ^ 2 * L * 2 ≤ N ^ 2 * L * m := mul_le_mul_of_nonneg_left hm2' hA
  have k4 : m ≤ N ^ 2 * L := by nlinarith
  have k5 : 1 ≤ N ^ 2 * L := by nlinarith
  nlinarith

theorem asym_log (n : ℕ) (hn : 10 ^ 12 ≤ n) :
    26 * Real.logb 2 n ≤ Real.sqrt n ∧ 100 ≤ Real.sqrt n := by
  have hn' : (10 : ℝ) ^ 12 ≤ n := by exact_mod_cast hn
  set q := (n : ℝ) ^ ((1 : ℝ) / 4) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq4 : q ^ 4 = n := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsq : Real.sqrt n = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hq1000 : 1000 ≤ q := by
    by_contra h
    push Not at h
    have : q ^ 4 < 1000 ^ 4 := by
      apply pow_lt_pow_left₀ h hq0 (by norm_num)
    rw [hq4] at this
    norm_num at this hn'
    linarith
  have hlog : Real.log n ≤ q / (1 / 4) := Real.log_le_rpow_div (by positivity) (by norm_num)
  have hl2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hLq : Real.logb 2 n ≤ 6 * q := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have : 0 ≤ q := hq0
    nlinarith
  rw [hsq]
  constructor <;> nlinarith

theorem closure_deg (n NB : ℕ) (B : SimpleGraph (Fin NB)) (U : Set (Fin (2 ^ bits n)))
    (hn : 10 ^ 12 ≤ n) (hadm : Admissible n) (hB : BaseConditions n NB B)
    (hU : U.ncard ≤ 2 ^ Nat.sqrt n) :
    ∀ S : Finset (Fin NB), S.Nonempty → (∀ v ∈ S, v ∈ seedClosure n NB B U) →
      ∃ v ∈ S, Nat.card {u // u ∈ S ∧ B.Adj v u} ≤ 2 := by
  classical
  intro S hS hSc
  obtain ⟨hn1, hss, hdep, -⟩ := hadm
  obtain ⟨-, -, -, -, hgir⟩ := hB
  set s := Nat.sqrt n with hsdef
  have hsR : (s : ℝ) = Real.sqrt n := by
    rw [← Real.sqrt_mul_self (Nat.cast_nonneg s)]
    congr 1; exact_mod_cast hss
  obtain ⟨hlogm, hm100⟩ := asym_log n hn
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ s := by rw [hsR]; linarith
    exact_mod_cast this
  set ℓ := depth n s with hℓdef
  have hℓ : (ℓ : ℝ) = 10 * (n : ℝ) ^ 2 * logN n := by
    rw [hℓdef, hdep s hs1 le_rfl, hsR]
    have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc Real.sqrt n * 10 * n * Real.sqrt n * logN n
        = 10 * n * (Real.sqrt n * Real.sqrt n) * logN n := by ring
      _ = _ := by rw [this]; ring
  have hL1 : 1 ≤ logN n := by
    unfold logN
    rw [show (1 : ℝ) = Real.logb 2 2 by simp]
    apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    have : (2 : ℝ) ≤ 10 ^ 12 := by norm_num
    have : (10 : ℝ) ^ 12 ≤ n := by exact_mod_cast hn
    linarith
  set r := 2 * ℓ + 3 with hrdef
  have hrR : (r : ℝ) = 20 * (n : ℝ) ^ 2 * logN n + 3 := by
    rw [hrdef]; push_cast; rw [hℓ]; ring
  set gB := 100 * (n : ℝ) ^ 2 * Real.sqrt n * logN n with hgB
  set P : Set (Fin NB) := {u | ∃ v ∈ U, baseProjection n NB v = some u} with hPdef
  have hSP : ∀ v ∈ S, v ∈ closure B r P := hSc
  by_cases hPe : P = ∅
  · exfalso
    obtain ⟨v, hv⟩ := hS
    have := hSP v hv
    unfold SignFreeOracle.Separation.closure at this
    rw [hPe] at this
    have hsub := Set.biInter_subset_of_mem (s := {S : Set (Fin NB) | ∅ ⊆ S ∧ PathClosed B r S})
      (t := fun S => S) (x := (∅ : Set (Fin NB)))
      ⟨subset_rfl, fun a _ _ ha => absurd ha (Set.notMem_empty a)⟩
    exact Set.notMem_empty v (hsub this)
  obtain ⟨u0, hu0⟩ := Set.nonempty_iff_ne_empty.mpr hPe
  have hPfin : P.Finite := Set.toFinite P
  set t := hPfin.toFinset with htdef
  have htP : (t : Set (Fin NB)) = P := hPfin.coe_toFinset
  have htcard : t.card = P.ncard := (Set.ncard_eq_toFinset_card P hPfin).symm
  have hPU : P.ncard ≤ U.ncard := by
    have hsub : P ⊆ (fun v => (baseProjection n NB v).getD u0) '' U := by
      rintro u ⟨v, hv, hvu⟩
      exact ⟨v, hv, by simp [hvu]⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite U))
  have ht1 : 1 ≤ t.card := by
    rw [htcard]
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hPfin).mpr ⟨u0, hu0⟩).ne'
  have hts : t.card ≤ 2 ^ s := by omega
  have hg : 4 * (r : ℝ) * Real.logb 2 (2 * r * (t.card : ℝ)) + 4 ≤ gB := by
    rw [hrR, hgB]
    have htR1 : (1 : ℝ) ≤ t.card := by exact_mod_cast ht1
    have htm : Real.logb 2 (t.card : ℝ) ≤ Real.sqrt n := by
      rw [← hsR]
      have : (t.card : ℝ) ≤ 2 ^ s := by exact_mod_cast hts
      calc Real.logb 2 (t.card : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ s) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) this
        _ = s := by rw [Real.logb_pow]; simp
    exact asym_A n (Real.sqrt n) (logN n) t.card (Real.sq_sqrt (Nat.cast_nonneg n)) hL1
      (by unfold logN at *; linarith) hm100 htR1 htm rfl
  have h28 := (lemma_2_8 B t r gB ht1 (by omega) hg hgir).2
  rw [htP] at h28
  by_contra hall
  push Not at hall
  set H : SimpleGraph {x // x ∈ S} := B.comap Subtype.val with hH
  have hne : Nonempty {x // x ∈ S} := by obtain ⟨v, hv⟩ := hS; exact ⟨⟨v, hv⟩⟩
  have hgirH : GirthAtLeast H (⌈gB⌉₊ : ℕ) := by
    intro v p hp
    let f : H →g B := ⟨Subtype.val, fun h => h⟩
    have hp' : (p.map f).IsCycle := hp.map Subtype.val_injective
    have := hgir _ (p.map f) hp'
    rw [SimpleGraph.Walk.length_map] at this
    exact_mod_cast Nat.ceil_le.mpr this
  have hcardS : Fintype.card {x // x ∈ S} = S.card := Fintype.card_coe S
  have hdegH : ∀ v : {x // x ∈ S}, 3 ≤ Nat.card {u : {x // x ∈ S} // H.Adj v u} := by
    intro v
    have := hall v.1 v.2
    have heq : Nat.card {u : {x // x ∈ S} // H.Adj v u} = Nat.card {u // u ∈ S ∧ B.Adj v.1 u} := by
      apply Nat.card_congr
      exact {
        toFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
        invFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
        left_inv := fun u => rfl
        right_inv := fun u => rfl }
    omega
  have havg : (3 : ℝ) ≤ avgDegree H := by
    unfold avgDegree
    have hpos : (0 : ℝ) < Fintype.card {x // x ∈ S} := by
      rw [hcardS]; exact_mod_cast Finset.card_pos.mpr hS
    rw [le_div_iff₀ hpos]
    have : ∑ v : {x // x ∈ S}, (3 : ℝ) ≤ ∑ v : {x // x ∈ S}, (Nat.card {u // H.Adj v u} : ℝ) :=
      Finset.sum_le_sum (fun v _ => by exact_mod_cast hdegH v)
    simpa [Finset.sum_const, Finset.card_univ, mul_comm] using this
  have hmoore := lemma_2_6 H ⌈gB⌉₊ 3 hgirH (by norm_num) havg
  rw [hcardS] at hmoore
  norm_num at hmoore
  have hSle : S.card ≤ (closure B r P).ncard := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard (fun v hv => hSP v hv) (Set.toFinite _)
  have hB' := asym_B n (Real.sqrt n) (logN n) (Real.sq_sqrt (Nat.cast_nonneg n)) hL1 (by linarith)
  have hexp : 2 * r + s ≤ (⌈gB⌉₊ - 1) / 2 := by
    have h1 : (4 * r + 2 * s + 3 : ℝ) ≤ ⌈gB⌉₊ := by
      have := Nat.le_ceil gB
      rw [hrR, hsR]
      linarith
    have h2 : 4 * r + 2 * s + 3 ≤ ⌈gB⌉₊ := by exact_mod_cast h1
    omega
  have hpow : 2 * r * 2 ^ s ≤ 2 ^ ((⌈gB⌉₊ - 1) / 2) := by
    calc 2 * r * 2 ^ s ≤ 2 ^ (2 * r) * 2 ^ s := by
          apply Nat.mul_le_mul_right
          exact (Nat.lt_two_pow_self).le
      _ = 2 ^ (2 * r + s) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hexp
  have hmoore' : 2 ^ ((⌈gB⌉₊ - 1) / 2) ≤ S.card := by exact_mod_cast hmoore
  have : 2 * r * t.card ≤ 2 * r * 2 ^ s := Nat.mul_le_mul_left _ hts
  omega

theorem closure_pathClosed {W : Type} [DecidableEq W] (G : SimpleGraph W) (r : ℕ) (U : Set W) :
    PathClosed G r (closure G r U) := by
  intro a b ins ha hb hab h1 h2 hnd hch v hv
  unfold SignFreeOracle.Separation.closure at ha hb ⊢
  rw [Set.mem_iInter₂] at ha hb ⊢
  intro S hS
  exact hS.2 a b ins (ha S hS) (hb S hS) hab h1 h2 hnd hch v hv

theorem setDist_adj {W : Type} (B : SimpleGraph W) (S : Set W) {a b : W} (hab : B.Adj a b)
    (d : ℕ) (ha : setDist B S a = d) : setDist B S b ≤ (d + 1 : ℕ) := by
  obtain ⟨s, hs, P, -, hl⟩ := shortest_walk B S a d ha
  have := setDist_le_walk B S hs (SimpleGraph.Walk.cons hab.symm P)
  simpa [hl] using this

theorem mem_of_setDist_zero {W : Type} (B : SimpleGraph W) (S : Set W) {a : W}
    (ha : setDist B S a = ((0 : ℕ) : ℕ∞)) : a ∈ S := by
  obtain ⟨s, hs, P, -, hl⟩ := shortest_walk B S a 0 ha
  have := SimpleGraph.Walk.eq_of_length_eq_zero hl
  rw [this]; exact hs

theorem r_lt_gB (n : ℕ) (hn : 10 ^ 12 ≤ n) (hadm : Admissible n) :
    ((2 * depth n (Nat.sqrt n) + 3 : ℕ) : ℝ) + 2 ≤ 100 * (n : ℝ) ^ 2 * Real.sqrt n * logN n := by
  obtain ⟨hn1, hss, hdep, -⟩ := hadm
  set s := Nat.sqrt n with hsdef
  have hsR : (s : ℝ) = Real.sqrt n := by
    rw [← Real.sqrt_mul_self (Nat.cast_nonneg s)]
    congr 1; exact_mod_cast hss
  obtain ⟨hlogm, hm100⟩ := asym_log n hn
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ s := by rw [hsR]; linarith
    exact_mod_cast this
  have hℓ : (depth n s : ℝ) = 10 * (n : ℝ) ^ 2 * logN n := by
    rw [hdep s hs1 le_rfl, hsR]
    have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc Real.sqrt n * 10 * n * Real.sqrt n * logN n
        = 10 * n * (Real.sqrt n * Real.sqrt n) * logN n := by ring
      _ = _ := by rw [this]; ring
  have hL1 : 1 ≤ logN n := by
    unfold logN
    rw [show (1 : ℝ) = Real.logb 2 2 by simp]
    apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    have : (2 : ℝ) ≤ 10 ^ 12 := by norm_num
    have : (10 : ℝ) ^ 12 ≤ n := by exact_mod_cast hn
    linarith
  have hB' := asym_B n (Real.sqrt n) (logN n) (Real.sq_sqrt (Nat.cast_nonneg n)) hL1 (by linarith)
  push_cast
  rw [hℓ]
  nlinarith

theorem baseDistance_base (n NB : ℕ) (B : SimpleGraph (Fin NB)) (S : Set (Fin NB))
    (v : Fin (2 ^ bits n)) (hv : v.val < NB) :
    baseDistance n NB B S v = setDist B S ⟨v.val, hv⟩ := by
  unfold baseDistance baseProjection
  simp only [hv, dif_pos]
  rfl

theorem baseDistance_dec (n NB : ℕ) (B : SimpleGraph (Fin NB)) (S : Set (Fin NB))
    (v : Fin (2 ^ bits n)) (hfs : 0 < forestSize n) (hv : NB ≤ v.val)
    (hb : (v.val - NB) / forestSize n < NB) :
    baseDistance n NB B S v = setDist B S ⟨(v.val - NB) / forestSize n, hb⟩ := by
  have hlt : v.val < nonisolatedSize n NB := by
    unfold nonisolatedSize
    have h1 : v.val - NB < forestSize n * NB := by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hfs).mp hb
    have : NB * (1 + forestSize n) = NB + forestSize n * NB := by ring
    omega
  unfold baseDistance baseProjection
  simp only [show ¬ v.val < NB by omega, dif_neg, not_false_eq_true, hlt, if_true, hb, dif_pos]
  rfl

noncomputable def hfun (n NB : ℕ) (B : SimpleGraph (Fin NB)) (S : Set (Fin NB))
    (v : Fin (2 ^ bits n)) : ℕ :=
  (baseDistance n NB B S v).toNat +
    (if v.val < NB then 0 else (v.val - NB) % forestSize n + 1)

theorem hfun_parent (n NB : ℕ) (B : SimpleGraph (Fin NB)) (S : Set (Fin NB))
    (a b : Fin (2 ^ bits n)) (h : (a.val, b.val) ∈ decorationEdges n NB) :
    hfun n NB B S a < hfun n NB B S b := by
  obtain ⟨hfs, hyb, hub, hx⟩ := dec_struct h
  have hbd := baseDistance_dec n NB B S b hfs hyb hub
  unfold hfun
  rw [hbd, if_neg (show ¬ b.val < NB by omega)]
  rcases hx with hx | ⟨hxa, hxu, hxy⟩
  · have ha : a.val < NB := by omega
    rw [baseDistance_base n NB B S a ha, if_pos ha]
    have : (⟨a.val, ha⟩ : Fin NB) = ⟨(b.val - NB) / forestSize n, hub⟩ := Fin.ext hx
    rw [this]; omega
  · rw [baseDistance_dec n NB B S a hfs hxa (by rw [hxu]; exact hub),
      if_neg (show ¬ a.val < NB by omega)]
    have : (⟨(a.val - NB) / forestSize n, by rw [hxu]; exact hub⟩ : Fin NB) =
        ⟨(b.val - NB) / forestSize n, hub⟩ := Fin.ext hxu
    rw [this]
    have e1 := Nat.div_add_mod (a.val - NB) (forestSize n)
    have e2 := Nat.div_add_mod (b.val - NB) (forestSize n)
    rw [hxu] at e1
    have : (a.val - NB) % forestSize n < (b.val - NB) % forestSize n := by omega
    omega

theorem yes_adj_cases (n NB : ℕ) (B : SimpleGraph (Fin NB)) (v w : Fin (2 ^ bits n))
    (h : (yesGraph n NB B).Adj v w) :
    (∃ (hv : v.val < NB) (hw : w.val < NB), B.Adj ⟨v.val, hv⟩ ⟨w.val, hw⟩) ∨
      (v.val, w.val) ∈ decorationEdges n NB ∨ (w.val, v.val) ∈ decorationEdges n NB := h.2

theorem base_adj (n NB : ℕ) (B : SimpleGraph (Fin NB)) (v u : Fin (2 ^ bits n))
    (hv : v.val < NB) (hu : u.val < NB) (h : (yesGraph n NB B).Adj v u) :
    B.Adj ⟨v.val, hv⟩ ⟨u.val, hu⟩ := by
  rcases yes_adj_cases n NB B v u h with ⟨_, _, hb⟩ | hd | hd
  · exact hb
  · exact absurd (dec_struct hd).2.1 (by omega)
  · exact absurd (dec_struct hd).2.1 (by omega)

theorem base_dist (n NB : ℕ) (B : SimpleGraph (Fin NB)) (U : Set (Fin (2 ^ bits n)))
    (v : Fin (2 ^ bits n)) (hv : v.val < NB) (hvr : v ∈ retained n NB B U) :
    ∃ d, d ≤ depth n (Nat.sqrt n) + 1 ∧
      setDist B (seedClosure n NB B U) ⟨v.val, hv⟩ = d ∧
      hfun n NB B (seedClosure n NB B U) v = d := by
  have hle : baseDistance n NB B (seedClosure n NB B U) v ≤
      ((depth n (Nat.sqrt n) + 1 : ℕ) : ℕ∞) := by
    simp only [retained, boundary, Set.mem_union, Set.mem_setOf_eq] at hvr
    rcases hvr with h | h
    · exact h.trans (by exact_mod_cast Nat.le_succ _)
    · exact h.2.le
  rw [baseDistance_base n NB B _ v hv] at hle
  have hne : setDist B (seedClosure n NB B U) ⟨v.val, hv⟩ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.coe_ne_top _) hle
  refine ⟨(setDist B (seedClosure n NB B U) ⟨v.val, hv⟩).toNat, ?_, (ENat.coe_toNat hne).symm, ?_⟩
  · rw [← ENat.coe_toNat hne] at hle
    exact_mod_cast hle
  · unfold hfun
    rw [baseDistance_base n NB B _ v hv, if_pos hv]
    rfl

theorem base_ne (n NB : ℕ) (B : SimpleGraph (Fin NB)) (U : Set (Fin (2 ^ bits n)))
    (hn : 10 ^ 12 ≤ n) (hadm : Admissible n) (hB : BaseConditions n NB B)
    (v w : Fin (2 ^ bits n)) (hv : v.val < NB) (hw : w.val < NB)
    (hadj : B.Adj ⟨v.val, hv⟩ ⟨w.val, hw⟩) (hvC : (⟨v.val, hv⟩ : Fin NB) ∉ seedClosure n NB B U)
    (hvr : v ∈ retained n NB B U) (hwr : w ∈ retained n NB B U) :
    hfun n NB B (seedClosure n NB B U) w ≠ hfun n NB B (seedClosure n NB B U) v := by
  obtain ⟨dv, hdv, hsv, hhv⟩ := base_dist n NB B U v hv hvr
  obtain ⟨dw, hdw, hsw, hhw⟩ := base_dist n NB B U w hw hwr
  rw [hhv, hhw]
  intro heq
  subst heq
  have hd1 : 1 ≤ dw := by
    by_contra h
    have h0 : dw = 0 := by omega
    rw [h0] at hsv
    exact hvC (mem_of_setDist_zero B _ hsv)
  have hrg := r_lt_gB n hn hadm
  apply no_level_edge B _ hB.2.2.2.2 (2 * depth n (Nat.sqrt n) + 3) (seedClosure n NB B U)
    (closure_pathClosed B _ _) hadj dw hd1 hsv hsw (by omega)
  have : ((2 * dw + 1 : ℕ) : ℝ) ≤ ((2 * depth n (Nat.sqrt n) + 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * dw + 1 ≤ 2 * depth n (Nat.sqrt n) + 3)
  linarith

theorem base_uniq (n NB : ℕ) (B : SimpleGraph (Fin NB)) (U : Set (Fin (2 ^ bits n)))
    (hn : 10 ^ 12 ≤ n) (hadm : Admissible n) (hB : BaseConditions n NB B)
    (v w w' : Fin (2 ^ bits n)) (hv : v.val < NB) (hw : w.val < NB) (hw' : w'.val < NB)
    (hadj : B.Adj ⟨v.val, hv⟩ ⟨w.val, hw⟩) (hadj' : B.Adj ⟨v.val, hv⟩ ⟨w'.val, hw'⟩)
    (hvC : (⟨v.val, hv⟩ : Fin NB) ∉ seedClosure n NB B U)
    (hvr : v ∈ retained n NB B U) (hwr : w ∈ retained n NB B U) (hwr' : w' ∈ retained n NB B U)
    (hlt : hfun n NB B (seedClosure n NB B U) w < hfun n NB B (seedClosure n NB B U) v)
    (hlt' : hfun n NB B (seedClosure n NB B U) w' < hfun n NB B (seedClosure n NB B U) v) :
    w = w' := by
  obtain ⟨dv, hdv, hsv, hhv⟩ := base_dist n NB B U v hv hvr
  obtain ⟨dw, hdw, hsw, hhw⟩ := base_dist n NB B U w hw hwr
  obtain ⟨dw', hdw', hsw', hhw'⟩ := base_dist n NB B U w' hw' hwr'
  rw [hhv, hhw] at hlt
  rw [hhv, hhw'] at hlt'
  have h1 := setDist_adj B _ hadj.symm dw hsw
  have h2 := setDist_adj B _ hadj'.symm dw' hsw'
  rw [hsv] at h1 h2
  have h1' : dv ≤ dw + 1 := by exact_mod_cast h1
  have h2' : dv ≤ dw' + 1 := by exact_mod_cast h2
  have e1 : dw = dv - 1 := by omega
  have e2 : dw' = dv - 1 := by omega
  by_contra hne
  have hne' : (⟨w.val, hw⟩ : Fin NB) ≠ ⟨w'.val, hw'⟩ := by
    intro h; apply hne; rw [Fin.mk.injEq] at h; exact Fin.ext h
  have hrg := r_lt_gB n hn hadm
  rw [e1] at hsw; rw [e2] at hsw'
  apply no_two_down B _ hB.2.2.2.2 (2 * depth n (Nat.sqrt n) + 3) (seedClosure n NB B U)
    (closure_pathClosed B _ _) hadj hadj' hne' (dv - 1)
    (by rw [hsv]; congr 1; omega) hsw hsw' (by omega)
  have : ((2 * (dv - 1) + 2 : ℕ) : ℝ) ≤ ((2 * depth n (Nat.sqrt n) + 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * (dv - 1) + 2 ≤ 2 * depth n (Nat.sqrt n) + 3)
  linarith

theorem main_3_11 : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
      ∀ U : Set (Fin (2 ^ bits n)), U.ncard ≤ 2 ^ Nat.sqrt n →
        Degenerate (noGraph n NB B U) 2 := by
  refine ⟨10 ^ 12, fun n hn hadm NB B hB U hU => ?_⟩
  classical
  set Sc := seedClosure n NB B U with hSc
  let C : Set (Fin (2 ^ bits n)) := {v | ∃ hv : v.val < NB, (⟨v.val, hv⟩ : Fin NB) ∈ Sc}
  apply gen_deg (noGraph n NB B U) C (hfun n NB B Sc)
  · intro S hS hSC
    let S' : Finset (Fin NB) := Finset.univ.filter (fun w => ∃ v ∈ S, v.val = w.val)
    have hS'ne : S'.Nonempty := by
      obtain ⟨v, hvS⟩ := hS
      obtain ⟨hv, _⟩ := hSC v hvS
      exact ⟨⟨v.val, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvS, rfl⟩⟩
    have hS'c : ∀ w ∈ S', w ∈ seedClosure n NB B U := by
      intro w hw
      obtain ⟨v, hvS, hvw⟩ := (Finset.mem_filter.mp hw).2
      obtain ⟨hv, hmem⟩ := hSC v hvS
      have : (⟨v.val, hv⟩ : Fin NB) = w := Fin.ext hvw
      rw [this] at hmem; exact hmem
    obtain ⟨w, hwS', hw2⟩ := closure_deg n NB B U hn hadm hB hU S' hS'ne hS'c
    obtain ⟨v, hvS, hvw⟩ := (Finset.mem_filter.mp hwS').2
    obtain ⟨hv, _⟩ := hSC v hvS
    have hwv : w = ⟨v.val, hv⟩ := Fin.ext hvw.symm
    refine ⟨v, hvS, le_trans ?_ hw2⟩
    let f : {u // u ∈ S ∧ (noGraph n NB B U).Adj v u} → {u // u ∈ S' ∧ B.Adj w u} :=
      fun u => ⟨⟨u.1.val, (hSC u.1 u.2.1).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1, u.2.1, rfl⟩,
        hwv ▸ base_adj n NB B v u.1 hv (hSC u.1 u.2.1).1 u.2.2.1⟩
    apply Nat.card_le_card_of_injective f
    intro a b hab
    have := congrArg (fun x => x.1.val) hab
    simp only [f] at this
    exact Subtype.ext (Fin.ext this)
  · intro v ⟨hv, hmem⟩
    unfold hfun
    rw [baseDistance_base n NB B Sc v hv, setDist_mem B Sc hmem, if_pos hv]
    rfl
  · intro v hvC w hadj
    rcases yes_adj_cases n NB B v w hadj.1 with ⟨hv, hw, hb⟩ | hd | hd
    · exact base_ne n NB B U hn hadm hB v w hv hw hb (fun h => hvC ⟨hv, h⟩) hadj.2.1 hadj.2.2
    · have := hfun_parent n NB B Sc v w hd; omega
    · have := hfun_parent n NB B Sc w v hd; omega
  · intro v hvC w w' hw hw' hlt hlt'
    by_cases hv : v.val < NB
    · have hwb : ∀ x, (noGraph n NB B U).Adj v x → hfun n NB B Sc x < hfun n NB B Sc v →
          ∃ hx : x.val < NB, B.Adj ⟨v.val, hv⟩ ⟨x.val, hx⟩ := by
        intro x hx hxl
        rcases yes_adj_cases n NB B v x hx.1 with ⟨_, hxb, hb⟩ | hd | hd
        · exact ⟨hxb, hb⟩
        · have := hfun_parent n NB B Sc v x hd; omega
        · exact absurd (dec_struct hd).2.1 (by omega)
      obtain ⟨hwb', hb⟩ := hwb w hw hlt
      obtain ⟨hwb'', hb'⟩ := hwb w' hw' hlt'
      exact base_uniq n NB B U hn hadm hB v w w' hv hwb' hwb'' hb hb' (fun h => hvC ⟨hv, h⟩)
        hw.2.1 hw.2.2 hw'.2.2 hlt hlt'
    · have hpar : ∀ x, (noGraph n NB B U).Adj v x → hfun n NB B Sc x < hfun n NB B Sc v →
          (x.val, v.val) ∈ decorationEdges n NB := by
        intro x hx hxl
        rcases yes_adj_cases n NB B v x hx.1 with ⟨hvb, _, _⟩ | hd | hd
        · exact absurd hvb hv
        · have := hfun_parent n NB B Sc v x hd; omega
        · exact hd
      exact Fin.ext (dec_unique (hpar w hw hlt) (hpar w' hw' hlt'))

end SignFreeOracle.Separation.SPECB

open SignFreeOracle.Separation QAlgorithms.Complexity QAdvFew.PoQOracle in
theorem solution : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
      ∀ U : Set (Fin (2 ^ bits n)), U.ncard ≤ 2 ^ Nat.sqrt n →
        Degenerate (noGraph n NB B U) 2 :=
  SignFreeOracle.Separation.SPECB.main_3_11
