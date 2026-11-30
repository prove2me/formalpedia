-- Prove2me | solution 1 for MSTCuts2027.Parallel.Supplement.merge_second_mincuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:12:48.203608+00:00
-- url     : https://prove2.me/submissions/7e777d52-56b4-419b-92c9-863360d330e1

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_a0.hex_58.Def_MSTCuts2027_Parallel_Supplement_SecondCutModel
import Definitions.hex_a9.hex_13.Def_MSTCuts2027_Parallel_Supplement_SecondAlgorithms
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_31.hex_d2.Thm_FlowsNetworks_MultiTerminal_maximal_spanning_subtree_iff
import Theorems.hex_9c.hex_89.Thm_MSTCuts2027_Parallel_Supplement_second_mincut_type1
import Theorems.hex_22.hex_82.Thm_MSTCuts2027_Parallel_Supplement_equal_cross_mincut_values

open MSTCuts2027.Parallel MSTCuts2027.Parallel.Supplement FlowsNetworks.MultiTerminal

namespace Thm5Aux

section cuts
variable {V : Type} [Fintype V]

theorem lam_le' (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v) :
    lam F u v ≤ F C :=
  csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, h, rfl⟩

theorem lam_eq' (F : Finset V → ℝ) {u v : V} {C : Finset V} (hC : IsMincut F u v C) :
    lam F u v = F C := by
  apply le_antisymm (lam_le' F hC.1)
  apply le_csInf (s := F '' {D : Finset V | Separates D u v}) ⟨F C, C, hC.1, rfl⟩
  rintro y ⟨D, hD, rfl⟩
  exact hC.2 D hD

theorem lam2_le' (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v)
    (h' : lam F u v < F C) : lam2 F u v ≤ F C :=
  csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, ⟨h, h'⟩, rfl⟩

theorem second_val (F : Finset V → ℝ) {u v : V} {E : Finset V} (h : IsSecondMincut F u v E) :
    F E = lam2 F u v := by
  apply le_antisymm _ (lam2_le' F h.1 h.2.1)
  apply le_csInf (s := F '' {D : Finset V | Separates D u v ∧ lam F u v < F D})
    ⟨F E, E, ⟨h.1, h.2.1⟩, rfl⟩
  rintro y ⟨D, hD, rfl⟩
  exact h.2.2 D hD.1 hD.2

theorem exists_second [DecidableEq V] (F : Finset V → ℝ) {u v : V} {C : Finset V}
    (h : Separates C u v) (h' : lam F u v < F C) :
    ∃ D, IsSecondMincut F u v D ∧ F D = lam2 F u v := by
  classical
  have hs : ({D : Finset V | Separates D u v ∧ lam F u v < F D} : Set (Finset V)).Nonempty :=
    ⟨C, h, h'⟩
  obtain ⟨D, hD, hm⟩ := Set.exists_min_image _ F (Set.toFinite _) hs
  have hD2 : IsSecondMincut F u v D := ⟨hD.1, hD.2, fun C' h1 h2 => hm C' ⟨h1, h2⟩⟩
  exact ⟨D, hD2, second_val F hD2⟩

end cuts

section seps
variable {V : Type} [DecidableEq V]

theorem sep_swap' {D : Finset V} {x u v : V} (h1 : Separates D x u) (h2 : ¬ Separates D u v) :
    Separates D x v := by
  unfold Separates at *; tauto

theorem sep_swap2 {D : Finset V} {x u v : V} (h1 : Separates D u v) (h2 : ¬ (x ∈ D ↔ u ∈ D)) :
    x ∈ D ↔ v ∈ D := by
  unfold Separates at *; tauto

theorem sep_swap3 {D : Finset V} {a u v : V} (h1 : Separates D a v) (h2 : ¬ Separates D u v) :
    Separates D u a := by
  unfold Separates at *; tauto

end seps

section elim
variable {V : Type} [Fintype V] [DecidableEq V]

theorem elim_one (F : Finset V → ℝ) (hF : IsSymmetricCutFunction F) (hex : SecondMincutsExist F)
    {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) (hlt : lam F x u < lam F u v)
    (heq : lam F x u = lam F x v) {D : Finset V} (hD : IsMincut F u v D)
    (hside : x ∈ D ↔ u ∈ D) :
    lam2 F x v ≤ lam2 F x u ∧
      (IsSecondMincut F x v D ∨ ∀ E, IsSecondMincut F x u E → IsSecondMincut F x v E) := by
  obtain ⟨C0, h1, h2⟩ := hex x u hxu
  obtain ⟨E0, hE0, hE0v⟩ := exists_second F h1 h2
  rcases second_mincut_type1 F hF u v x hxu hxv hlt heq D hD hside with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩
  · refine ⟨?_, Or.inl h2⟩
    rw [← hE0v]
    by_cases hs : Separates E0 u v
    · rw [h1]; exact lam_le' F hs
    · exact lam2_le' F (sep_swap' hE0.1 hs) (by rw [← heq]; exact hE0.2.1)
  · refine ⟨?_, Or.inr fun E hE => (h2 E).2 hE⟩
    rw [← hE0v, ← second_val F ((h2 E0).2 hE0)]

def Px (F : Finset V → ℝ) (C : Set (Finset V)) (x : V) (B : Finset V) (a : V) : Prop :=
  a ∈ B ∧ (∀ w ∈ B, (∃ D ∈ C, IsSecondMincut F x w D) ∨
      ∀ E, IsSecondMincut F x a E → IsSecondMincut F x w E) ∧
    ∀ w ∈ B, lam2 F x w ≤ lam2 F x a

theorem proxy_exists (F : Finset V → ℝ) (hF : IsSymmetricCutFunction F) (hex : SecondMincutsExist F)
    (C : Set (Finset V)) (V₂ : Finset V) (x : V) (hx : x ∉ V₂)
    (hcr : ∀ a ∈ V₂, ∀ v ∈ V₂, a ≠ v →
      lam F x a < lam F a v ∧ lam F x a = lam F x v ∧ ∃ D ∈ C, IsMincut F a v D) :
    ∀ B : Finset V, B ⊆ V₂ → B.Nonempty → ∃ a, Px F C x B a := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro _ h; exact absurd h (by simp)
  | @insert v B hvB ih =>
    intro hsub _
    have hv : v ∈ V₂ := hsub (Finset.mem_insert_self _ _)
    have hB : B ⊆ V₂ := fun y hy => hsub (Finset.mem_insert_of_mem hy)
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · subst hBe
      refine ⟨v, by simp, ?_, ?_⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hw
        subst hw; exact Or.inr fun E h => h
      · intro w hw
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hw
        subst hw; exact le_rfl
    obtain ⟨a, haB, hcov, hmax⟩ := ih hB hBne
    have ha : a ∈ V₂ := hB haB
    have hav : a ≠ v := fun h => hvB (h ▸ haB)
    obtain ⟨hlt, heq, D, hDC, hD⟩ := hcr a ha v hv hav
    have hxa : x ≠ a := fun h => hx (h ▸ ha)
    have hxv : x ≠ v := fun h => hx (h ▸ hv)
    by_cases hside : x ∈ D ↔ a ∈ D
    · obtain ⟨hl, hc⟩ := elim_one F hF hex hxa hxv hlt heq hD hside
      refine ⟨a, Finset.mem_insert_of_mem haB, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · rcases hc with h | h
          · exact Or.inl ⟨D, hDC, h⟩
          · exact Or.inr h
        · exact hcov w hw
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hl
        · exact hmax w hw
    · have hside' : x ∈ D ↔ v ∈ D := sep_swap2 hD.1 hside
      have hD' : IsMincut F v a D := (isMincut_comm F a v D).1 hD
      have hlt' : lam F x v < lam F v a := by rw [← heq, lam_comm F v a]; exact hlt
      obtain ⟨hl, hc⟩ := elim_one F hF hex hxv hxa hlt' heq.symm hD' hside'
      refine ⟨v, Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact Or.inr fun E h => h
        · rcases hcov w hw with h | h
          · exact Or.inl h
          · rcases hc with h' | h'
            · exact Or.inl ⟨D, hDC, h D h'⟩
            · exact Or.inr fun E hE => h E (h' E hE)
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact le_rfl
        · exact (hmax w hw).trans hl

theorem lam2_cross (F : Finset V → ℝ) (hex : SecondMincutsExist F) {u a v : V} (hav : a ≠ v)
    (hequ : lam F u v = lam F u a) (hlt : lam F u a < lam F a v) (hmax : lam2 F u v ≤ lam2 F u a)
    {D : Finset V} (hD : IsMincut F a v D) : lam2 F u v ≤ lam2 F a v := by
  have hFD : F D = lam F a v := (lam_eq' F hD).symm
  obtain ⟨C0, h1, h2⟩ := hex a v hav
  obtain ⟨E, hE, hEv⟩ := exists_second F h1 h2
  have h3 : lam F a v < lam2 F a v := by rw [← hEv]; exact hE.2.1
  refine le_trans ?_ h3.le
  by_contra hc
  push Not at hc
  by_cases hs : Separates D u v
  · have := lam2_le' F hs (by rw [hFD, hequ]; exact hlt); linarith
  · have := lam2_le' F (sep_swap3 hD.1 hs) (by rw [hFD]; exact hlt); linarith

end elim

theorem walk_cross_mem {α : Type} {G : SimpleGraph α} (R : α → Prop) :
    ∀ {a b : α} (q : G.Walk a b), R a → ¬ R b → ∃ c d, s(c, d) ∈ q.edges ∧ R c ∧ ¬ R d := by
  intro a b q
  induction q with
  | nil => intro h h'; exact absurd h h'
  | @cons a c b h _ ih =>
    intro ha hb
    by_cases hc : R c
    · obtain ⟨x, y, hx, h1, h2⟩ := ih hc hb
      exact ⟨x, y, by simp [hx], h1, h2⟩
    · exact ⟨a, c, by simp, ha, hc⟩

theorem bottleneck_transfer {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (H : SimpleGraph α) (a : Sym2 α → ℝ)
    (hbot : ∀ u v : α, u ≠ v → ∃ q : H.Walk u v, ∀ e ∈ q.edges, a s(u, v) ≤ a e) :
    (∃ T, IsMaximalSpanningSubtree H T a) ∧
      ∀ T, IsMaximalSpanningSubtree H T a → IsMaximalSpanningSubtree ⊤ T a := by
  classical
  have hconn : H.Connected := by
    refine SimpleGraph.Connected.mk (fun u v => ?_)
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl _
    · obtain ⟨q, -⟩ := hbot u v h; exact ⟨q⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨T0, hT0le, hT0⟩ := hconn.exists_isTree_le
    obtain ⟨T, hT, hTmax⟩ := Set.exists_max_image {T : SimpleGraph α | IsSpanningSubtree H T}
      (length a) (Set.toFinite _) ⟨T0, hT0le, hT0⟩
    exact ⟨T, hT, fun T' h' => hTmax T' h'⟩
  · intro T hT
    have hout := (maximal_spanning_subtree_iff H T hconn a hT.1).1 hT
    have hTs : IsSpanningSubtree ⊤ T := ⟨le_top, hT.1.2⟩
    refine (maximal_spanning_subtree_iff ⊤ T SimpleGraph.connected_top a hTs).2 ?_
    intro x y hxy hnT p hp f hf
    induction f using Sym2.ind with
    | h c0 d0 =>
    have hTf : T.Adj c0 d0 := p.edges_subset_edgeSet hf
    have hxy' : ¬ (T.deleteEdges {s(c0, d0)}).Reachable x y := by
      rintro ⟨r⟩
      let r' : T.Walk x y := r.mapLe (SimpleGraph.deleteEdges_le _)
      have huniq := hT.1.2.isAcyclic.path_unique ⟨p, hp⟩ ⟨r'.bypass, r'.bypass_isPath⟩
      have hpe : p = r'.bypass := congrArg Subtype.val huniq
      rw [hpe] at hf
      have h1 := r'.edges_bypass_subset_edges hf
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at h1
      have h2 := r.edges_subset_edgeSet h1
      rw [SimpleGraph.edgeSet_deleteEdges] at h2
      exact h2.2 rfl
    obtain ⟨q, hq⟩ := hbot x y hxy
    obtain ⟨c, d, hcd, hc, hd⟩ := walk_cross_mem
      (fun z => (T.deleteEdges {s(c0, d0)}).Reachable x z) q (SimpleGraph.Reachable.refl x) hxy'
    have hle := hq _ hcd
    by_cases hg : s(c, d) = s(c0, d0)
    · rw [← hg]; exact hle
    have hHcd : H.Adj c d := q.edges_subset_edgeSet hcd
    have hnTcd : ¬ T.Adj c d := by
      intro h
      apply hd
      exact hc.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨h, by simpa using hg⟩))
    let P : T.Path c d := (hT.1.2.connected.preconnected c d).some.toPath
    have hfP : s(c0, d0) ∈ P.1.edges := by
      by_contra hn
      apply hd
      refine hc.trans ⟨P.1.toDeleteEdges {s(c0, d0)} ?_⟩
      intro g hg' hg''
      simp only [Set.mem_singleton_iff] at hg''
      subst hg''
      exact hn hg'
    exact hle.trans (hout c d hHcd hnTcd P.1 P.2 _ hfP)

theorem tree_bot2 {n : ℕ} (F : Finset (Fin n) → ℝ) (S : Finset (Fin n))
    (T : SimpleGraph {y // y ∈ S}) (h : IsMST2On F S T) :
    ∀ u v : {y // y ∈ S}, u ≠ v →
      ∃ p : T.Walk u v, ∀ e ∈ p.edges, capacity2On F S s(u, v) ≤ capacity2On F S e := by
  classical
  intro u v huv
  have : Nonempty {y // y ∈ S} := ⟨u⟩
  by_cases hadj : T.Adj u v
  · exact ⟨.cons hadj .nil, by simp⟩
  · have hout := (maximal_spanning_subtree_iff ⊤ T SimpleGraph.connected_top _ h.1).1 h
    let p := (h.1.2.connected.preconnected u v).some.toPath
    exact ⟨p.1, fun e he => hout u v (by simpa using huv) hadj p.1 p.2 e he⟩

theorem map_bot2 {n : ℕ} (F : Finset (Fin n) → ℝ) {S W : Finset (Fin n)}
    (T : SimpleGraph {y // y ∈ S}) (hT : IsMST2On F S T) (H : SimpleGraph {y // y ∈ W})
    (ι : T →g H) (hι : ∀ y, (ι y).1 = y.1) (u v : {y // y ∈ S}) (huv : u ≠ v)
    (x y : {y // y ∈ W}) (hx : ι u = x) (hy : ι v = y) :
    ∃ q : H.Walk x y, ∀ e ∈ q.edges, capacity2On F W s(x, y) ≤ capacity2On F W e := by
  subst hx hy
  obtain ⟨p, hp⟩ := tree_bot2 F S T hT u v huv
  refine ⟨p.map ι, fun e he => ?_⟩
  rw [SimpleGraph.Walk.edges_map, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  have hc : ∀ e'' : Sym2 {y // y ∈ S}, capacity2On F W (Sym2.map ι e'') = capacity2On F S e'' := by
    intro e''
    induction e'' using Sym2.ind with
    | h a b =>
      show lam2 F (ι a).1 (ι b).1 = lam2 F a.1 b.1
      rw [hι, hι]
  rw [hc]
  have h0 : capacity2On F W s(ι u, ι v) = capacity2On F S s(u, v) := by
    show lam2 F (ι u).1 (ι v).1 = lam2 F u.1 v.1
    rw [hι, hι]
  rw [h0]
  exact hp e' he'

def inl1 {n : ℕ} {V1 V2 : Finset (Fin n)} (T1 : SimpleGraph {y // y ∈ V1})
    (T2 : SimpleGraph {y // y ∈ V2}) (P : Finset (Fin n × Fin n)) :
    T1 →g mergeGraph T1 T2 P where
  toFun y := ⟨y.1, Finset.mem_union_left _ y.2⟩
  map_rel' := by
    intro a b h
    exact ⟨fun he => T1.ne_of_adj h (Subtype.ext (Subtype.mk.inj he)), Or.inl ⟨a.2, b.2, h⟩⟩

def inl2 {n : ℕ} {V1 V2 : Finset (Fin n)} (T1 : SimpleGraph {y // y ∈ V1})
    (T2 : SimpleGraph {y // y ∈ V2}) (P : Finset (Fin n × Fin n)) :
    T2 →g mergeGraph T1 T2 P where
  toFun y := ⟨y.1, Finset.mem_union_right _ y.2⟩
  map_rel' := by
    intro a b h
    exact ⟨fun he => T2.ne_of_adj h (Subtype.ext (Subtype.mk.inj he)),
      Or.inr (Or.inl ⟨a.2, b.2, h⟩)⟩

theorem merge_mst2 {n : ℕ} (F : Finset (Fin n) → ℝ) (V1 V2 : Finset (Fin n)) (hd : Disjoint V1 V2)
    (T1 : SimpleGraph {y // y ∈ V1}) (T2 : SimpleGraph {y // y ∈ V2})
    (h1 : IsMST2On F V1 T1) (h2 : IsMST2On F V2 T2) (P : Finset (Fin n × Fin n))
    (hcross : ∀ u ∈ V1, ∀ v ∈ V2, ∃ a ∈ V2, (u, a) ∈ P ∧ lam2 F u v ≤ lam2 F u a ∧
      (a ≠ v → lam2 F u v ≤ lam2 F a v)) :
    (∃ T, IsMaximalSpanningSubtree (mergeGraph T1 T2 P) T (capacity2On F (V1 ∪ V2))) ∧
      ∀ T, IsMaximalSpanningSubtree (mergeGraph T1 T2 P) T (capacity2On F (V1 ∪ V2)) →
        IsMST2On F (V1 ∪ V2) T := by
  classical
  set H := mergeGraph T1 T2 P with hH
  obtain ⟨⟨z, hz⟩⟩ := h1.1.2.connected.nonempty
  have : Nonempty {y // y ∈ V1 ∪ V2} := ⟨⟨z, Finset.mem_union_left _ hz⟩⟩
  have hι1 : ∀ y, (inl1 T1 T2 P y).1 = y.1 := fun y => rfl
  have hι2 : ∀ y, (inl2 T1 T2 P y).1 = y.1 := fun y => rfl
  have hne : ∀ a b : Fin n, a ∈ V1 → b ∈ V2 → a ≠ b := by
    intro a b ha hb hab
    subst hab
    exact Finset.disjoint_left.1 hd ha hb
  have cross : ∀ x y : {y // y ∈ V1 ∪ V2}, x.1 ∈ V1 → y.1 ∈ V2 →
      ∃ q : H.Walk x y, ∀ e ∈ q.edges, capacity2On F (V1 ∪ V2) s(x, y) ≤ capacity2On F (V1 ∪ V2) e := by
    rintro ⟨x, hxW⟩ ⟨y, hyW⟩ hx hy
    simp only at hx hy
    have hcap : ∀ (a b : {y // y ∈ V1 ∪ V2}), capacity2On F (V1 ∪ V2) s(a, b) = lam2 F a.1 b.1 :=
      fun a b => rfl
    obtain ⟨a, ha, hP, hle, htri0⟩ := hcross x hx y hy
    · let wa : {y // y ∈ V1 ∪ V2} := ⟨a, Finset.mem_union_right _ ha⟩
      have hadj : H.Adj ⟨x, hxW⟩ wa :=
        ⟨fun he => hne x a hx ha (congrArg Subtype.val he), Or.inr (Or.inr (Or.inl hP))⟩
      by_cases hay : a = y
      · subst hay
        refine ⟨.cons hadj .nil, ?_⟩
        intro e he
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he
        subst he; exact le_rfl
      · obtain ⟨q2, hq2⟩ := map_bot2 F T2 h2 H (inl2 T1 T2 P) hι2 ⟨a, ha⟩ ⟨y, hy⟩
          (fun he => hay (congrArg Subtype.val he)) wa ⟨y, hyW⟩ rfl rfl
        refine ⟨.cons hadj q2, ?_⟩
        have htri : lam2 F x y ≤ lam2 F a y := htri0 hay
        intro e he
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · rw [hcap, hcap]; exact hle
        · rw [hcap]
          have := hq2 e he
          rw [hcap] at this
          exact htri.trans this
  apply bottleneck_transfer H
  intro x y hxy
  rcases Finset.mem_union.1 x.2 with hx | hx <;> rcases Finset.mem_union.1 y.2 with hy | hy
  · exact map_bot2 F T1 h1 H (inl1 T1 T2 P) hι1 ⟨x.1, hx⟩ ⟨y.1, hy⟩
      (fun he => hxy (Subtype.ext (Subtype.mk.inj he))) x y rfl rfl
  · exact cross x y hx hy
  · obtain ⟨q, hq⟩ := cross y x hy hx
    refine ⟨q.reverse, fun e he => ?_⟩
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    rw [Sym2.eq_swap]; exact hq e he
  · exact map_bot2 F T2 h2 H (inl2 T1 T2 P) hι2 ⟨x.1, hx⟩ ⟨y.1, hy⟩
      (fun he => hxy (Subtype.ext (Subtype.mk.inj he))) x y rfl rfl


end Thm5Aux

open Thm5Aux

theorem solution (n : ℕ) (F : Finset (Fin n) → ℝ) (hF : IsSymmetricCutFunction F)
    (hex : SecondMincutsExist F) (V₁ V₂ : Finset (Fin n)) (hdisj : Disjoint V₁ V₂)
    (h₁ : ∀ a ∈ V₁, ∀ b ∈ V₁, a ≠ b → ∀ x ∈ V₁, ∀ y ∈ V₂, lam F x y < lam F a b)
    (h₂ : ∀ a ∈ V₂, ∀ b ∈ V₂, a ≠ b → ∀ x ∈ V₁, ∀ y ∈ V₂, lam F x y < lam F a b)
    (C : Set (Finset (Fin n)))
    (hC₁ : ∀ a ∈ V₁, ∀ b ∈ V₁, a ≠ b →
      (∃ D ∈ C, IsMincut F a b D) ∧ ∃ D ∈ C, IsSecondMincut F a b D)
    (hC₂ : ∀ a ∈ V₂, ∀ b ∈ V₂, a ≠ b →
      (∃ D ∈ C, IsMincut F a b D) ∧ ∃ D ∈ C, IsSecondMincut F a b D)
    (T₁ : SimpleGraph {y // y ∈ V₁}) (T₂ : SimpleGraph {y // y ∈ V₂})
    (hT₁ : IsMST2On F V₁ T₁) (hT₂ : IsMST2On F V₂ T₂) (hcard : V₁.card ≤ V₂.card) :
    ∃ P : Finset (Fin n × Fin n), P ⊆ V₁ ×ˢ V₂ ∧ P.card = V₁.card ∧
      (∀ S : Fin n × Fin n → Finset (Fin n), (∀ q ∈ P, IsSecondMincut F q.1 q.2 (S q)) →
        ∀ x ∈ V₁, ∀ y ∈ V₂,
          ∃ D ∈ C ∪ ((P.image S : Finset (Finset (Fin n))) : Set (Finset (Fin n))),
            IsSecondMincut F x y D) ∧
      (∃ T, FlowsNetworks.MultiTerminal.IsMaximalSpanningSubtree (mergeGraph T₁ T₂ P) T
          (capacity2On F (V₁ ∪ V₂))) ∧
      (∀ T, FlowsNetworks.MultiTerminal.IsMaximalSpanningSubtree (mergeGraph T₁ T₂ P) T
          (capacity2On F (V₁ ∪ V₂)) → IsMST2On F (V₁ ∪ V₂) T) ∧
      (∀ x ∈ V₁, ∀ x' ∈ V₁, ∀ y ∈ V₂, ∀ y' ∈ V₂, lam F x y = lam F x' y') := by
  classical
  have h₁' : ∀ a ∈ V₁, ∀ b ∈ V₁, a ≠ b → ∀ x ∈ V₁, ∀ y ∈ V₂, lam F x y ≤ lam F a b :=
    fun a ha b hb hab x hx y hy => (h₁ a ha b hb hab x hx y hy).le
  have h₂' : ∀ a ∈ V₂, ∀ b ∈ V₂, a ≠ b → ∀ x ∈ V₁, ∀ y ∈ V₂, lam F x y ≤ lam F a b :=
    fun a ha b hb hab x hx y hy => (h₂ a ha b hb hab x hx y hy).le
  have heqc := equal_cross_mincut_values F hF V₁ V₂ hdisj h₁' h₂'
  have hnot : ∀ x ∈ V₁, x ∉ V₂ := fun x hx h => Finset.disjoint_left.1 hdisj hx h
  have hV2ne : V₂.Nonempty := by
    obtain ⟨⟨z, hz⟩⟩ := hT₂.1.2.connected.nonempty
    exact ⟨z, hz⟩
  have hpx : ∀ x, ∃ a, x ∈ V₁ → Px F C x V₂ a := by
    intro x
    by_cases hx : x ∈ V₁
    · obtain ⟨a, ha⟩ := proxy_exists F hF hex C V₂ x (hnot x hx)
        (fun a ha v hv hav => ⟨h₂ a ha v hv hav x hx a ha, heqc x hx x hx a ha v hv,
          (hC₂ a ha v hv hav).1⟩) V₂ subset_rfl hV2ne
      exact ⟨a, fun _ => ha⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose f hf using hpx
  have hmemP : ∀ x ∈ V₁, (x, f x) ∈ V₁.image (fun x => (x, f x)) :=
    fun x hx => Finset.mem_image_of_mem _ hx
  have hcross : ∀ u ∈ V₁, ∀ v ∈ V₂, ∃ a ∈ V₂, (u, a) ∈ V₁.image (fun x => (x, f x)) ∧
      lam2 F u v ≤ lam2 F u a ∧ (a ≠ v → lam2 F u v ≤ lam2 F a v) := by
    intro u hu v hv
    have ha : f u ∈ V₂ := (hf u hu).1
    refine ⟨f u, ha, hmemP u hu, (hf u hu).2.2 v hv, fun hav => ?_⟩
    obtain ⟨D, -, hD⟩ := (hC₂ (f u) ha v hv hav).1
    exact lam2_cross F hex hav (heqc u hu u hu v hv (f u) ha)
      (h₂ (f u) ha v hv hav u hu (f u) ha) ((hf u hu).2.2 v hv) hD
  have hm := merge_mst2 F V₁ V₂ hdisj T₁ T₂ hT₁ hT₂ _ hcross
  refine ⟨V₁.image (fun x => (x, f x)), ?_, ?_, ?_, hm.1, hm.2, heqc⟩
  · intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_product.2 ⟨hx, (hf x hx).1⟩
  · exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
  · intro S hS x hx y hy
    rcases (hf x hx).2.1 y hy with ⟨D, hD, h⟩ | h
    · exact ⟨D, Or.inl hD, h⟩
    · exact ⟨S (x, f x), Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem S (hmemP x hx))),
        h _ (hS _ (hmemP x hx))⟩
