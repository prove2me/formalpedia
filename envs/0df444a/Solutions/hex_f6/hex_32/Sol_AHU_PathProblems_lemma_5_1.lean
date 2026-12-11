-- Prove2me | solution 1 for AHU.PathProblems.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:13:27.94986+00:00
-- url     : https://prove2.me/submissions/447025a8-f868-44ef-82f6-536c106362dd

import Mathlib
import Definitions.hex_38.hex_62.Def_AHU_PathProblems_SpanningTree

set_option autoImplicit false

namespace AHU.PathProblems

open SimpleGraph

theorem lemma_5_1 {V : Type*} [Fintype V] (G H : SimpleGraph V) (hG : G.Connected)
    (hH : IsSpanningTree G H) :
    (∀ v₁ v₂ : V, ∃! p : H.Walk v₁ v₂, p.IsPath) ∧
    (∀ e ∈ G.edgeSet, e ∉ H.edgeSet →
      ∃! C : Set (Sym2 V), ∃ (u : V) (p : (H ⊔ SimpleGraph.fromEdgeSet {e}).Walk u u),
        p.IsCycle ∧ {x | x ∈ p.edges} = C) := by
  obtain ⟨hHle, hHtree⟩ := hH
  refine ⟨fun v₁ v₂ => hHtree.existsUnique_path v₁ v₂, ?_⟩
  intro e heG heH
  obtain ⟨a, b, heq⟩ : ∃ a b, e = s(a, b) := by
    have h := Sym2.exists (f := fun x => x = e)
    obtain ⟨x, y, hxy⟩ := h.mp ⟨e, rfl⟩
    exact ⟨x, y, hxy.symm⟩
  have hadjG : G.Adj a b := by rw [← mem_edgeSet, ← heq]; exact heG
  have hne_ab : a ≠ b := hadjG.ne
  have hHnadj : ¬ H.Adj a b := by
    intro h
    exact heH (by rw [heq, mem_edgeSet]; exact h)
  set H' := H ⊔ SimpleGraph.fromEdgeSet {e} with hH'def
  have hH'adj : ∀ x y : V, H'.Adj x y ↔ H.Adj x y ∨ s(x, y) = e := by
    intro x y
    rw [hH'def, sup_adj, fromEdgeSet_adj]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr (Set.mem_singleton_iff.mp h)
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨Set.mem_singleton_iff.mpr h, ?_⟩
        rintro rfl
        rw [heq] at h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne_ab (h1 ▸ h2.symm ▸ rfl)
        · exact hne_ab (h1 ▸ h2 ▸ rfl)
  have hadj' : H'.Adj a b := (hH'adj a b).mpr (Or.inr heq.symm)
  have hadj'ba : H'.Adj b a := hadj'.symm
  have hleH' : H ≤ H' := le_sup_left
  -- The unique `H`-path from `a` to `b`.
  obtain ⟨q, hqpath, hquniq⟩ := hHtree.existsUnique_path a b
  have hqeq : ∀ r : H.Walk a b, r.IsPath → r = q := fun r hr => hquniq r hr
  -- Canonical cycle in `H'`: new edge `a-b`, then `q` reversed from `b` to `a`.
  have hqnotmem : e ∉ q.edges := by
    intro h
    exact heH (q.edges_subset_edgeSet h)
  have hq'path : (q.mapLe hleH').IsPath := by
    simpa using hqpath
  have hc0cycle : ((Walk.cons hadj' Walk.nil).append (q.mapLe hleH').reverse).IsCycle := by
    have hcons : (Walk.cons hadj' (q.mapLe hleH').reverse).IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨hq'path.reverse, ?_⟩
      rw [Walk.edges_reverse, Walk.edges_mapLe_eq_edges]
      intro hmem
      rw [List.mem_reverse] at hmem
      rw [← heq] at hmem
      exact hqnotmem hmem
    have happ : (Walk.cons hadj' Walk.nil).append (q.mapLe hleH').reverse
        = Walk.cons hadj' (q.mapLe hleH').reverse := by
      simp [Walk.append, Walk.cons_append]
    rwa [happ]
  have hc0edges : ((Walk.cons hadj' Walk.nil).append (q.mapLe hleH').reverse).edges
      = s(a, b) :: (q.mapLe hleH').reverse.edges := by
    simp [Walk.edges_append, Walk.edges_reverse, Walk.edges_mapLe_eq_edges]
  -- The edge set of the canonical cycle.
  set C0 : Set (Sym2 V) := {x | x ∈ ((Walk.cons hadj' Walk.nil).append (q.mapLe hleH').reverse).edges} with hC0
  have hC0eq : C0 = insert e {x | x ∈ q.edges} := by
    ext x
    simp only [hC0, hc0edges, List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff]
    rw [Walk.edges_reverse, Walk.edges_mapLe_eq_edges, List.mem_reverse]
    constructor
    · rintro (h | h)
      · exact Or.inl (by rw [h]; exact heq.symm)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (by rw [h]; exact heq)
      · exact Or.inr h
  refine ⟨C0, ⟨a, (Walk.cons hadj' Walk.nil).append (q.mapLe hleH').reverse, hc0cycle, rfl⟩, ?_⟩
  -- Uniqueness: any `H'`-cycle has edge set `C0`.
  rintro C ⟨u, c, hcyc, hcycC⟩
  classical
  rw [← hcycC, hC0eq]
  -- Every edge of an `H'`-walk is an `H`-edge or equals `e`.
  have hedge : ∀ f ∈ c.edges, f ∈ H.edgeSet ∨ f = e := by
    intro f hf
    have hf' : f ∈ H'.edgeSet := c.edges_subset_edgeSet hf
    rw [hH'def, edgeSet_sup, edgeSet_fromEdgeSet] at hf'
    rcases hf' with hfH | hfE
    · exact Or.inl hfH
    · exact Or.inr (Set.mem_singleton_iff.mp hfE.1)
  -- Step 1: `e ∈ c.edges` (otherwise `c` transfers to an `H`-cycle).
  have he_mem : e ∈ c.edges := by
    by_contra hcon
    have hall : ∀ f ∈ c.edges, f ∈ H.edgeSet := by
      intro f hf
      rcases hedge f hf with h | h
      · exact h
      · exact absurd (h ▸ hf) hcon
    have hcycH : (c.transfer H hall).IsCycle := hcyc.transfer hall
    exact hHtree.isAcyclic (c.transfer H hall) hcycH
  -- Step 2: rotate `c` so that it starts at `a`.
  have ha_mem : a ∈ c.support := by
    -- `e = s(a,b)` occurs in `c.edges`, so `a` is in its support.
    rw [heq] at he_mem
    exact c.fst_mem_support_of_mem_edges he_mem
  set cr := c.rotate a ha_mem with hcrdef
  have hcr_cyc : cr.IsCycle := by
    rw [hcrdef]
    exact hcyc.rotate ha_mem
  have hcr_edges : ∀ x, x ∈ cr.edges ↔ x ∈ c.edges := by
    intro x
    rw [hcrdef]
    exact (Walk.rotate_edges c a ha_mem).perm.mem_iff
  -- Split `cr` as a `cons`: `cr = cons h₁ t` with `t` a path from `cr.snd` to `a`.
  have hcr_nnil : ¬ cr.Nil := hcr_cyc.not_nil
  have hcr_eq : Walk.cons (cr.adj_snd hcr_nnil) cr.tail = cr := cr.cons_tail_eq hcr_nnil
  have htpath : cr.tail.IsPath := by
    rw [← hcr_eq] at hcr_cyc
    exact (Walk.cons_isCycle_iff cr.tail (cr.adj_snd hcr_nnil)).mp hcr_cyc |>.1
  have hfirst : s(a, cr.snd) ∈ cr.edges := cr.mk_start_snd_mem_edges hcr_nnil
  have hlast : s(cr.penultimate, a) ∈ cr.edges :=
    cr.mk_penultimate_end_mem_edges hcr_nnil
  -- The middle part `cr.tail.dropLast` : `cr.snd → cr.penultimate`, an `H'`-path.
  have hmidpath : cr.tail.dropLast.IsPath := htpath.dropLast
  -- `e` is the first edge or the last edge of `cr`.
  have hfirstlast : s(a, cr.snd) = e ∨ s(cr.penultimate, a) = e := by
    have hmem : e ∈ cr.edges := (hcr_edges e).mpr he_mem
    rw [heq, Walk.mk_mem_edges_iff_exists] at hmem
    obtain ⟨i, hi, hieq⟩ := hmem
    have hlen : 3 ≤ cr.length := hcr_cyc.three_le_length
    rw [Sym2.eq_iff] at hieq
    rcases hieq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi0 : i = 0 := by
        rcases (hcr_cyc.getVert_endpoint_iff hi.le).mp h1 with h | h
        · exact h
        · omega
      subst hi0
      left
      have hg0 : cr.getVert 0 = a := Walk.getVert_zero cr
      rw [heq, Sym2.eq_iff]
      exact Or.inl ⟨rfl, h2⟩
    · have hi1 : i + 1 = cr.length := by
        rcases (hcr_cyc.getVert_endpoint_iff (Nat.succ_le_of_lt hi)).mp h2 with h | h
        · omega
        · exact h
      right
      have hpen : cr.penultimate = cr.getVert i := by
        unfold Walk.penultimate
        congr 1
        omega
      rw [hpen, heq, Sym2.eq_iff]
      exact Or.inr ⟨h1, rfl⟩
  have hcrset : {x | x ∈ cr.edges} = {x | x ∈ c.edges} := by
    ext x
    exact hcr_edges x
  have htail_edges : cr.edges = s(a, cr.snd) :: cr.tail.edges := by
    rw [← hcr_eq]
    simp [Walk.edges_cons]
  have hnodup : cr.edges.Nodup := hcr_cyc.isTrail.edges_nodup
  have hcrlen : 3 ≤ cr.length := hcr_cyc.three_le_length
  have htail_nnil : ¬ cr.tail.Nil := by
    intro hnil
    have h1 : cr.tail.length = 0 := Walk.length_eq_zero_iff.mpr hnil
    have h2 : cr.length = cr.tail.length + 1 := by
      conv_lhs => rw [← hcr_eq]
      rw [Walk.length_cons]
    omega
  have htail_eq : cr.tail = cr.tail.dropLast.concat (cr.tail.adj_penultimate htail_nnil) := by
    rw [Walk.concat_dropLast]
  have hpen_tail : cr.tail.penultimate = cr.penultimate := by
    show cr.tail.getVert (cr.tail.length - 1) = cr.getVert (cr.length - 1)
    rw [Walk.getVert_tail]
    have hle : cr.tail.length + 1 = cr.length := by
      have h := Walk.length_tail_add_one (p := cr) hcr_nnil
      omega
    congr 1
    omega
  have htail_edges_eq : cr.tail.edges = cr.tail.dropLast.edges ++ [s(cr.penultimate, a)] := by
    have h1 : cr.tail.edges = cr.tail.dropLast.edges ++ [s(cr.tail.penultimate, a)] := by
      rw [htail_eq, Walk.edges_concat]
      simp [List.concat_eq_append]
    have hcong : s(cr.tail.penultimate, a) = s(cr.penultimate, a) :=
      congrArg (fun x => s(x, a)) hpen_tail
    rw [hcong] at h1
    exact h1
  rcases hfirstlast with hfirst | hlast
  · -- Case 1: first edge is `e`; then `cr.snd = b` and `cr.tail` transfers to an `H`-path.
    have hsnd : cr.snd = b := by
      rw [heq, Sym2.eq_iff] at hfirst
      rcases hfirst with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2
      · exfalso
        have hgv : cr.getVert 1 = a := h2
        have h01 : (1 : ℕ) = 0 ∨ (1 : ℕ) = cr.length :=
          (hcr_cyc.getVert_endpoint_iff (by omega)).mp hgv
        omega
    have hnotmem : e ∉ cr.tail.edges := by
      rw [htail_edges, List.nodup_cons] at hnodup
      have hhead := hnodup.1
      exact hfirst ▸ hhead
    have hallH : ∀ f ∈ cr.tail.edges, f ∈ H.edgeSet := by
      intro f hf
      have hfcr : f ∈ cr.edges := htail_edges ▸ List.mem_cons_of_mem _ hf
      have hfc : f ∈ c.edges := (hcr_edges f).mp hfcr
      rcases hedge f hfc with h | h
      · exact h
      · exact absurd (h ▸ hf) hnotmem
    set tH := cr.tail.transfer H hallH with htHdef
    have htHpath : tH.IsPath := htpath.transfer hallH
    have htHedges : tH.edges = cr.tail.edges := cr.tail.edges_transfer hallH
    have htrev_eq : tH.reverse.copy rfl hsnd = q := by
      apply hqeq
      rw [Walk.isPath_copy]
      exact htHpath.reverse
    have htHredges : tH.reverse.edges = q.edges := by
      rw [← htrev_eq, Walk.edges_copy]
    -- Edge sets: `{x ∈ cr.edges} = insert e {x ∈ q.edges}` (goal already in this form).
    rw [← hcrset]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
    rw [htail_edges, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (by rw [hfirst] at h; exact h.symm ▸ h)
      · right
        have hx : x ∈ tH.reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse, htHedges]
          exact h
        rwa [htHredges] at hx
    · rintro (h | h)
      · exact Or.inl (by rw [h, hfirst])
      · right
        have hx : x ∈ tH.reverse.edges := htHredges ▸ h
        rw [Walk.edges_reverse, List.mem_reverse, htHedges] at hx
        exact hx
  · -- Case 2: last edge is `e`; then `cr.penultimate = b` and `cr.dropLast` transfers to `q`.
    have hpen : cr.penultimate = b := by
      rw [heq, Sym2.eq_iff] at hlast
      rcases hlast with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact absurd h2 hne_ab
      · exact h1
    have hnotmem : e ∉ cr.dropLast.edges := by
      intro hmem
      -- `e` is the last edge of `cr` (`hlast`) and also lies in `cr.edges.dropLast`;
      -- nodup of a cycle's edges forbids a repeated edge.
      rw [Walk.edges_dropLast] at hmem
      have hne : cr.edges ≠ [] := by
        intro hnil
        have hlen0 : cr.edges.length = 0 := by simp [hnil]
        rw [Walk.length_edges] at hlen0
        omega
      have hgl : cr.edges.getLast hne = s(cr.penultimate, a) :=
        Walk.getLast_edges_eq_mk_penultimate_end _
      have hcount : List.count e cr.edges ≤ 1 := by
        have hnd : cr.edges.Nodup := hnodup
        rw [List.nodup_iff_count_le_one] at hnd
        exact hnd e
      have hge : 2 ≤ List.count e cr.edges := by
        have hsplit : cr.edges.dropLast ++ [cr.edges.getLast hne] = cr.edges :=
          List.dropLast_append_getLast hne
        have hcount2 := congrArg (List.count e) hsplit
        rw [List.count_append] at hcount2
        have hce : 1 ≤ List.count e cr.edges.dropLast := List.count_pos_iff.mpr hmem
        have hclast : List.count e [cr.edges.getLast hne] = 1 := by
          rw [hgl, ← hlast]
          simp
        omega
      omega
    have hallH : ∀ f ∈ cr.dropLast.edges, f ∈ H.edgeSet := by
      intro f hf
      have hfcr : f ∈ cr.edges := by
        rw [Walk.edges_dropLast] at hf
        exact List.mem_of_mem_dropLast hf
      have hfc : f ∈ c.edges := (hcr_edges f).mp hfcr
      rcases hedge f hfc with h | h
      · exact h
      · exact absurd (h ▸ hf) hnotmem
    set tH := cr.dropLast.transfer H hallH with htHdef
    have htHpath : tH.IsPath := by
      have h1 : cr.dropLast.IsPath := hcr_cyc.isPath_dropLast
      exact h1.transfer hallH
    have htHedges : tH.edges = cr.dropLast.edges := cr.dropLast.edges_transfer hallH
    have htH_eq : tH.copy rfl hpen = q := by
      apply hqeq
      rw [Walk.isPath_copy]
      exact htHpath
    have htHqedges : tH.edges = q.edges := by
      rw [← htH_eq, Walk.edges_copy]
    have hcr_eq2 : cr.dropLast.concat (cr.adj_penultimate hcr_nnil) = cr := by
      rw [Walk.concat_dropLast]
    have hcr_edges2 : cr.edges = cr.dropLast.edges ++ [s(cr.penultimate, a)] := by
      rw [← hcr_eq2, Walk.edges_concat]
      simp [List.concat_eq_append]
    rw [← hcrset]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
    rw [hcr_edges2, List.mem_append]
    constructor
    · rintro (h | h)
      · right
        have hx : x ∈ tH.edges := htHedges ▸ h
        rwa [htHqedges] at hx
      · simp only [List.mem_singleton] at h
        exact Or.inl (h.trans hlast)
    · rintro (h | h)
      · right
        simp only [List.mem_singleton]
        exact h.trans hlast.symm
      · left
        have hx : x ∈ tH.edges := htHqedges ▸ h
        rw [htHedges] at hx
        exact hx


end AHU.PathProblems

theorem solution {V : Type*} [Fintype V] (G H : SimpleGraph V) (hG : G.Connected)
    (hH : AHU.PathProblems.IsSpanningTree G H) :
    (∀ v₁ v₂ : V, ∃! p : H.Walk v₁ v₂, p.IsPath) ∧
    (∀ e ∈ G.edgeSet, e ∉ H.edgeSet →
      ∃! C : Set (Sym2 V), ∃ (u : V) (p : (H ⊔ SimpleGraph.fromEdgeSet {e}).Walk u u),
        p.IsCycle ∧ {x | x ∈ p.edges} = C) :=
  AHU.PathProblems.lemma_5_1 G H hG hH
