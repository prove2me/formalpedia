-- Prove2me | solution 1 for NicerEars.TSP.lemma_28
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:32:43.944757+00:00
-- url     : https://prove2.me/submissions/c1b795af-b59d-462d-8c83-301cde40723f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_48.hex_a8.Def_NicerEars_TSP_Ears
import Theorems.hex_c0.hex_bc.Thm_NicerEars_TSP_theorem_27

namespace NicerEars.TSP

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

namespace Ear

variable {G : Graph V E}

lemma card_edges (P : Ear G) : #P.edges = P.len := by
  rw [Ear.edges, Finset.card_image_of_injective _ P.edge_inj, Finset.card_univ,
    Fintype.card_fin]

lemma mem_edges (P : Ear G) (m : Fin P.len) : P.edge m ∈ P.edges :=
  Finset.mem_image_of_mem _ (Finset.mem_univ m)

lemma mem_verts (P : Ear G) (t : Fin (P.len + 1)) : P.vert t ∈ P.verts :=
  Finset.mem_image_of_mem _ (Finset.mem_univ t)

lemma inner_subset_verts (P : Ear G) : P.inner ⊆ P.verts := by
  intro v hv
  simp only [Ear.inner, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv
  obtain ⟨m, -, rfl⟩ := hv
  exact P.mem_verts m

lemma mem_inner_iff (P : Ear G) {v : V} :
    v ∈ P.inner ↔ ∃ t : Fin (P.len + 1), 0 < (t : ℕ) ∧ (t : ℕ) < P.len ∧ P.vert t = v := by
  simp only [Ear.inner, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨t, h1, h2, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t, ⟨h1, h2⟩, rfl⟩

lemma mem_verts_cases (P : Ear G) {v : V} (hv : v ∈ P.verts) :
    v ∈ P.inner ∨ v = P.first ∨ v = P.last := by
  simp only [Ear.verts, Finset.mem_image, Finset.mem_univ, true_and] at hv
  obtain ⟨t, rfl⟩ := hv
  rcases Nat.eq_zero_or_pos (t : ℕ) with h0 | h0
  · refine Or.inr (Or.inl ?_)
    simp only [Ear.first]
    congr 1
    exact Fin.ext h0
  · rcases lt_or_ge (t : ℕ) P.len with hlt | hge
    · exact Or.inl (P.mem_inner_iff.2 ⟨t, h0, hlt, rfl⟩)
    · refine Or.inr (Or.inr ?_)
      simp only [Ear.last]
      congr 1
      exact Fin.ext (le_antisymm (Nat.lt_succ_iff.1 t.isLt) hge)

lemma card_filter_inner (l : ℕ) :
    #((univ : Finset (Fin (l + 1))).filter (fun m : Fin (l + 1) => 0 < m.val ∧ m.val < l)) = l - 1 := by
  classical
  have : #((univ : Finset (Fin (l + 1))).filter (fun m : Fin (l + 1) => 0 < m.val ∧ m.val < l))
      = #(Finset.Ioo 0 l) := by
    refine Finset.card_nbij (fun (m : Fin (l + 1)) => (m : ℕ)) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hm
      simp only [Finset.mem_coe, Finset.mem_Ioo]
      exact ⟨hm.1, hm.2⟩
    · intro m _hm m' _hm' h
      exact Fin.ext h
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_Ioo] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and]
      exact ⟨hb.1, hb.2⟩
  rw [this, Nat.card_Ioo]
  omega

lemma vert_inj_inner (P : Ear G) {m m' : Fin (P.len + 1)}
    (hm : 0 < (m : ℕ) ∧ (m : ℕ) < P.len) (_hm' : 0 < (m' : ℕ) ∧ (m' : ℕ) < P.len)
    (h : P.vert m = P.vert m') : m = m' := by
  rcases P.vert_inj m m' h with h1 | h1
  · exact h1
  · exfalso
    have : m ∈ ({0, Fin.last P.len} : Set (Fin (P.len + 1))) := by
      rw [← h1]; left; rfl
    rcases this with h2 | h2
    · rw [h2] at hm; simp at hm
    · have : (m : ℕ) = P.len := by rw [h2]; simp
      omega

lemma card_inner (P : Ear G) : #P.inner = P.len - 1 := by
  classical
  rw [Ear.inner, Finset.card_image_of_injOn, card_filter_inner]
  intro m hm m' hm' h
  simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hm hm'
  exact P.vert_inj_inner hm hm' h

end Ear

namespace EarDecomposition

variable {G : Graph V E}

/-- The old vertex set before ear `i`. -/
def old (D : EarDecomposition G) (i : Fin D.k) : Finset V :=
  insert D.root ((univ.filter (fun j => j < i)).biUnion (fun j => (D.ear j).verts))

lemma attach' (D : EarDecomposition G) (i : Fin D.k) :
    (D.ear i).first ∈ D.old i ∧ (D.ear i).last ∈ D.old i ∧
      Disjoint (D.ear i).inner (D.old i) :=
  D.attach i

lemma edges_disjoint (D : EarDecomposition G) {i j : Fin D.k} (hij : i ≠ j) :
    Disjoint (D.ear i).edges (D.ear j).edges := by
  rw [Finset.disjoint_left]
  intro e hi hj
  obtain ⟨m, -, hu⟩ := D.edge_part e
  exact hij ((hu i hi).trans (hu j hj).symm)

lemma card_E (D : EarDecomposition G) : Fintype.card E = ∑ i, (D.ear i).len := by
  classical
  have hcov : (univ : Finset E) = univ.biUnion (fun i => (D.ear i).edges) := by
    ext e
    obtain ⟨i, hi, -⟩ := D.edge_part e
    simp only [Finset.mem_univ, true_iff]
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hi⟩
  rw [← Finset.card_univ, hcov,
    Finset.card_biUnion (fun i _ j _ hij => D.edges_disjoint hij)]
  exact Finset.sum_congr rfl (fun i _ => (D.ear i).card_edges)

lemma root_not_mem_inner (D : EarDecomposition G) (i : Fin D.k) :
    D.root ∉ (D.ear i).inner := by
  intro h
  exact (Finset.disjoint_left.1 (D.attach' i).2.2 h) (Finset.mem_insert_self _ _)

lemma inner_subset_old (D : EarDecomposition G) {i j : Fin D.k} (hji : j < i) :
    (D.ear j).inner ⊆ D.old i := by
  intro v hv
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, ?_, ?_⟩)
  · simp [hji]
  · exact (D.ear j).inner_subset_verts hv

lemma inner_disjoint (D : EarDecomposition G) {i j : Fin D.k} (hij : i ≠ j) :
    Disjoint (D.ear i).inner (D.ear j).inner := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact (Finset.disjoint_left.2 (fun v hv hv' =>
      (Finset.disjoint_left.1 (D.attach' j).2.2) hv' (D.inner_subset_old h hv))).symm.symm
  · exact Finset.disjoint_left.2 (fun v hv hv' =>
      (Finset.disjoint_left.1 (D.attach' i).2.2) hv (D.inner_subset_old h hv'))

lemma verts_subset_cover (D : EarDecomposition G) :
    ∀ (n : ℕ) (i : Fin D.k), (i : ℕ) = n →
      (D.ear i).verts ⊆ insert D.root (univ.biUnion fun j => (D.ear j).inner) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi v hv
    have hold : ∀ w ∈ D.old i,
        w ∈ insert D.root (univ.biUnion fun j => (D.ear j).inner) := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Finset.mem_insert_self _ _
      · obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.1 hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ih (j : ℕ) (by omega) j rfl hwj
    rcases (D.ear i).mem_verts_cases hv with h | h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h⟩)
    · exact hold _ (h ▸ (D.attach' i).1)
    · exact hold _ (h ▸ (D.attach' i).2.1)

lemma univ_eq_cover (D : EarDecomposition G) :
    (univ : Finset V) = insert D.root (univ.biUnion fun j => (D.ear j).inner) := by
  apply Finset.eq_of_subset_of_card_le
  · intro v _
    rcases D.vert_cover v with rfl | ⟨i, hi⟩
    · exact Finset.mem_insert_self _ _
    · exact D.verts_subset_cover (i : ℕ) i rfl hi
  · exact Finset.card_le_univ _

lemma card_V (D : EarDecomposition G) :
    Fintype.card V = 1 + ∑ i, ((D.ear i).len - 1) := by
  classical
  rw [← Finset.card_univ, D.univ_eq_cover, Finset.card_insert_of_notMem, Nat.add_comm,
    Finset.card_biUnion (fun i _ j _ hij => D.inner_disjoint hij)]
  · exact congrArg (fun x => 1 + x) (Finset.sum_congr rfl (fun i _ => (D.ear i).card_inner))
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 h
    exact D.root_not_mem_inner j hj

lemma card_E_add_one (D : EarDecomposition G) :
    Fintype.card E + 1 = Fintype.card V + D.k := by
  classical
  rw [D.card_E, D.card_V]
  have h : ∀ i : Fin D.k, (D.ear i).len = ((D.ear i).len - 1) + 1 := by
    intro i; have := (D.ear i).len_pos; omega
  calc (∑ i, (D.ear i).len) + 1
      = (∑ i, (((D.ear i).len - 1) + 1)) + 1 :=
        congrArg (· + 1) (Finset.sum_congr rfl (fun i _ => h i))
    _ = (∑ i, ((D.ear i).len - 1)) + D.k + 1 := by
        rw [Finset.sum_add_distrib]; simp
    _ = 1 + (∑ i, ((D.ear i).len - 1)) + D.k := by omega

end EarDecomposition

section Reach

variable {G : Graph V E}

lemma adj_of_mem (G : Graph V E) (F : Finset E) {e : E} (he : e ∈ F) {a b : V}
    (hab : G.ends e = s(a, b)) : (G.spanGraph F).Adj a b := by
  have hne : a ≠ b := by
    intro h
    subst h
    exact G.loopless e (by rw [hab]; simp)
  rw [Graph.spanGraph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨e, by simpa using he, hab⟩, hne⟩

lemma Ear.reach_step (P : Ear G) (S : Finset E) (a : ℕ) :
    ∀ (d : ℕ) (hb : a + d ≤ P.len),
      (∀ (m : ℕ) (hm : m < P.len), a ≤ m → m < a + d → P.edge ⟨m, hm⟩ ∉ S) →
      (G.spanGraph (univ \ S)).Reachable (P.vert ⟨a, by omega⟩) (P.vert ⟨a + d, by omega⟩) := by
  intro d
  induction d with
  | zero => intro _ _; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro hb hS
    have h1 : a + d ≤ P.len := by omega
    have r1 := ih h1 (fun m hm h2 h3 => hS m hm h2 (by omega))
    have hlt : a + d < P.len := by omega
    have hnot : P.edge ⟨a + d, hlt⟩ ∉ S := hS (a + d) hlt (by omega) (by omega)
    have hlink := P.link ⟨a + d, hlt⟩
    have hadj : (G.spanGraph (univ \ S)).Adj (P.vert ⟨a + d, by omega⟩)
        (P.vert ⟨a + d + 1, by omega⟩) := by
      refine adj_of_mem G _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩) ?_
      exact hlink
    exact r1.trans hadj.reachable

lemma Ear.reach_seg (P : Ear G) (S : Finset E) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ P.len)
    (hS : ∀ (m : ℕ) (hm : m < P.len), a ≤ m → m < b → P.edge ⟨m, hm⟩ ∉ S) :
    (G.spanGraph (univ \ S)).Reachable (P.vert ⟨a, by omega⟩) (P.vert ⟨b, by omega⟩) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact P.reach_step S a d hb hS

lemma Ear.reach_end (P : Ear G) (S : Finset E) (h1 : #(S ∩ P.edges) ≤ 1)
    (t : Fin (P.len + 1)) :
    (G.spanGraph (univ \ S)).Reachable (P.vert t) P.first ∨
      (G.spanGraph (univ \ S)).Reachable (P.vert t) P.last := by
  have htl : (t : ℕ) ≤ P.len := Nat.lt_succ_iff.1 t.isLt
  by_cases hex : ∃ (m : ℕ) (hm : m < P.len), m < (t : ℕ) ∧ P.edge ⟨m, hm⟩ ∈ S
  · right
    obtain ⟨m, hm, hmt, hmem⟩ := hex
    have key : ∀ (m' : ℕ) (hm' : m' < P.len), (t : ℕ) ≤ m' → P.edge ⟨m', hm'⟩ ∉ S := by
      intro m' hm' hge hmem'
      have hne : (⟨m, hm⟩ : Fin P.len) ≠ ⟨m', hm'⟩ := by
        intro h
        have : m = m' := congrArg Fin.val h
        omega
      have h2 : 1 < #(S ∩ P.edges) := by
        rw [Finset.one_lt_card]
        exact ⟨P.edge ⟨m, hm⟩, Finset.mem_inter.2 ⟨hmem, P.mem_edges _⟩,
          P.edge ⟨m', hm'⟩, Finset.mem_inter.2 ⟨hmem', P.mem_edges _⟩,
          fun h => hne (P.edge_inj h)⟩
      omega
    have hr := P.reach_seg S (t : ℕ) P.len htl le_rfl (fun m' hm' hge _ => key m' hm' hge)
    simpa [Ear.last, Fin.last] using hr
  · left
    push_neg at hex
    have hr := P.reach_seg S 0 (t : ℕ) (Nat.zero_le _) htl
      (fun m hm _ h3 => hex m hm h3)
    exact (by simpa [Ear.first] using hr : (G.spanGraph (univ \ S)).Reachable P.first
      (P.vert t)).symm

end Reach

section Connect

variable {G : Graph V E}

lemma EarDecomposition.reach_root (D : EarDecomposition G) (S : Finset E)
    (hS : ∀ i, #(S ∩ (D.ear i).edges) ≤ 1) (v : V) :
    (G.spanGraph (univ \ S)).Reachable v D.root := by
  classical
  have key : ∀ (n : ℕ) (i : Fin D.k), (i : ℕ) = n → ∀ w ∈ (D.ear i).verts,
      (G.spanGraph (univ \ S)).Reachable w D.root := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi w hw
      have hold : ∀ u ∈ D.old i, (G.spanGraph (univ \ S)).Reachable u D.root := by
        intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact SimpleGraph.Reachable.refl _
        · obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.1 hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ih (j : ℕ) (by omega) j rfl _ hwj
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hw
      rcases (D.ear i).reach_end S (hS i) t with h | h
      · exact h.trans (hold _ (D.attach' i).1)
      · exact h.trans (hold _ (D.attach' i).2.1)
  rcases D.vert_cover v with rfl | ⟨i, hi⟩
  · exact SimpleGraph.Reachable.refl _
  · exact key (i : ℕ) i rfl v hi

lemma EarDecomposition.connected_sdiff (D : EarDecomposition G) (S : Finset E)
    (hS : ∀ i, #(S ∩ (D.ear i).edges) ≤ 1) :
    (G.spanGraph (univ \ S)).Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (D.reach_root S hS u).trans (D.reach_root S hS v).symm, ⟨D.root⟩⟩

end Connect

section EarEnds

variable {G : Graph V E}

lemma Ear.exists_edge_at_first (P : Ear G) : ∃ e ∈ P.edges, P.first ∈ G.ends e := by
  refine ⟨P.edge ⟨0, P.len_pos⟩, P.mem_edges _, ?_⟩
  have h := P.link ⟨0, P.len_pos⟩
  have h2 : (⟨0, P.len_pos⟩ : Fin P.len).castSucc = (0 : Fin (P.len + 1)) := Fin.ext (by simp)
  rw [h, h2]
  exact Sym2.mem_mk_left _ _

lemma Ear.exists_edge_at_last (P : Ear G) : ∃ e ∈ P.edges, P.last ∈ G.ends e := by
  have hlt : P.len - 1 < P.len := by have := P.len_pos; omega
  refine ⟨P.edge ⟨P.len - 1, hlt⟩, P.mem_edges _, ?_⟩
  have h := P.link ⟨P.len - 1, hlt⟩
  have h2 : (⟨P.len - 1, hlt⟩ : Fin P.len).succ = Fin.last P.len := by
    apply Fin.ext
    have := P.len_pos
    simp
    omega
  rw [h, h2]
  exact Sym2.mem_mk_right _ _

lemma Ear.first_not_mem_inner (P : Ear G) : P.first ∉ P.inner := by
  intro h
  obtain ⟨t, ht0, htl, hvt⟩ := P.mem_inner_iff.1 h
  have h0 : P.vert t = P.vert 0 := hvt
  rcases P.vert_inj t 0 h0 with h1 | h1
  · rw [h1] at ht0; simp at ht0
  · have : t ∈ ({0, Fin.last P.len} : Set (Fin (P.len + 1))) := by rw [← h1]; left; rfl
    rcases this with h2 | h2
    · rw [h2] at ht0; simp at ht0
    · have : (t : ℕ) = P.len := by rw [h2]; simp
      omega

lemma Ear.last_not_mem_inner (P : Ear G) : P.last ∉ P.inner := by
  intro h
  obtain ⟨t, ht0, htl, hvt⟩ := P.mem_inner_iff.1 h
  have h0 : P.vert t = P.vert (Fin.last P.len) := hvt
  rcases P.vert_inj t (Fin.last P.len) h0 with h1 | h1
  · have : (t : ℕ) = P.len := by rw [h1]; simp
    omega
  · have : t ∈ ({0, Fin.last P.len} : Set (Fin (P.len + 1))) := by rw [← h1]; left; rfl
    rcases this with h2 | h2
    · rw [h2] at ht0; simp at ht0
    · have : (t : ℕ) = P.len := by rw [h2]; simp
      omega

end EarEnds

section Pairing

variable {G : Graph V E}

/-- For a non-pendant ear `i` there are two consecutive edges of the ear meeting at an internal
vertex `q` of the ear which is also an endpoint of another nontrivial ear; the latter contributes
the required third edge at `q`. -/
lemma EarDecomposition.exists_local (D : EarDecomposition G)
    (hnt : ∀ i, (D.ear i).IsNontrivial) (i : Fin D.k) :
    ∃ A : Finset E, A ⊆ (D.ear i).edges ∧ (D.IsPendant i → #A = 1) ∧
      (¬ D.IsPendant i → #A = 2 ∧ ∃ e e' e'' : E, ∃ v : V, e ≠ e' ∧ e ≠ e'' ∧ e' ≠ e'' ∧
        v ∈ G.ends e ∧ v ∈ G.ends e' ∧ v ∈ G.ends e'' ∧ A = {e, e'}) := by
  classical
  by_cases hpen : D.IsPendant i
  · exact ⟨{(D.ear i).edge ⟨0, (D.ear i).len_pos⟩},
      Finset.singleton_subset_iff.2 ((D.ear i).mem_edges _), fun _ => Finset.card_singleton _,
      fun h => absurd hpen h⟩
  · -- a nontrivial ear `j` is attached to ear `i` at an internal vertex `q`
    have hatt : ∃ j q, (D.ear j).IsNontrivial ∧ D.Attached j i q := by
      by_contra hc
      push_neg at hc
      exact hpen ⟨hnt i, fun j q hj => hc j q hj⟩
    obtain ⟨j, q, hjnt, hqin, hqend⟩ := hatt
    obtain ⟨t, ht0, htl, hvt⟩ := (D.ear i).mem_inner_iff.1 hqin
    -- `i ≠ j`, since `q` is internal to ear `i` but an endpoint of ear `j`
    have hij : i ≠ j := by
      rintro rfl
      rcases hqend with h | h
      · exact (D.ear i).first_not_mem_inner (h ▸ hqin)
      · exact (D.ear i).last_not_mem_inner (h ▸ hqin)
    -- the third edge, from ear `j`
    obtain ⟨e'', he''mem, he''q⟩ : ∃ e ∈ (D.ear j).edges, q ∈ G.ends e := by
      rcases hqend with h | h
      · obtain ⟨e, he, hq⟩ := (D.ear j).exists_edge_at_first
        exact ⟨e, he, h ▸ hq⟩
      · obtain ⟨e, he, hq⟩ := (D.ear j).exists_edge_at_last
        exact ⟨e, he, h ▸ hq⟩
    have hm1 : (t : ℕ) - 1 < (D.ear i).len := by omega
    set e : E := (D.ear i).edge ⟨(t : ℕ) - 1, hm1⟩ with he
    set e' : E := (D.ear i).edge ⟨(t : ℕ), htl⟩ with he'
    have hemem : e ∈ (D.ear i).edges := (D.ear i).mem_edges _
    have he'mem : e' ∈ (D.ear i).edges := (D.ear i).mem_edges _
    have hee' : e ≠ e' := by
      intro h
      have := congrArg Fin.val ((D.ear i).edge_inj h)
      simp at this
      omega
    have hout : ∀ x ∈ (D.ear i).edges, x ≠ e'' := by
      intro x hx hxe
      exact (Finset.disjoint_left.1 (D.edges_disjoint hij) hx) (hxe ▸ he''mem)
    -- `q` lies on both `e` and `e'`
    have hqe : q ∈ G.ends e := by
      rw [he, (D.ear i).link ⟨(t : ℕ) - 1, hm1⟩]
      have h2 : (⟨(t : ℕ) - 1, hm1⟩ : Fin (D.ear i).len).succ = t := by
        apply Fin.ext; simp; omega
      rw [h2, hvt]
      exact Sym2.mem_mk_right _ _
    have hqe' : q ∈ G.ends e' := by
      rw [he', (D.ear i).link ⟨(t : ℕ), htl⟩]
      have h2 : (⟨(t : ℕ), htl⟩ : Fin (D.ear i).len).castSucc = t := by
        apply Fin.ext; simp
      rw [h2, hvt]
      exact Sym2.mem_mk_left _ _
    refine ⟨{e, e'}, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hemem (Finset.singleton_subset_iff.2 he'mem)
    · exact fun h => absurd h hpen
    · refine fun _ => ⟨?_, e, e', e'', q, hee', hout e hemem, hout e' he'mem, hqe, hqe', he''q, rfl⟩
      rw [Finset.card_insert_of_notMem (by simpa using hee'), Finset.card_singleton]

/-- The removable pairing behind Lemma 28: for each non-pendant ear a pair of two consecutive
edges meeting at an internal vertex that carries another nontrivial ear, and for each pendant ear
a single unpaired edge.  This yields `|R| = 2k − π`. -/
theorem EarDecomposition.exists_removable_pairing (D : EarDecomposition G)
    (hnt : ∀ i, (D.ear i).IsNontrivial) :
    ∃ (R : Finset E) (Pairs : Finset (Finset E)),
      G.IsRemovablePairing R Pairs ∧ #R + D.numPendant = 2 * D.k := by
  classical
  choose A hsub hcard1 hcard2 using D.exists_local hnt
  refine ⟨univ.biUnion A, (univ.filter (fun i => ¬ D.IsPendant i)).image A, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- every pair consists of two edges of `R` meeting a third edge at a common vertex
    intro P hP
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨-, e, e', e'', v, h1, h2, h3, h4, h5, h6, h7⟩ := hcard2 i hi
    exact ⟨e, e', e'', v, h1, h2, h3, h4, h5, h6, h7,
      fun x hx => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩⟩
  · -- distinct pairs are disjoint
    intro P hP P' hP' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hP'
    have hii : i ≠ i' := by rintro rfl; exact hne rfl
    exact Finset.disjoint_of_subset_left (hsub i)
      (Finset.disjoint_of_subset_right (hsub i') (D.edges_disjoint hii))
  · -- removability: deleting at most one edge per pair keeps the graph connected
    intro S hSR hS1
    refine D.connected_sdiff S (fun i => ?_)
    have hSi : S ∩ (D.ear i).edges = S ∩ A i := by
      refine Finset.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨hxS, hxe⟩ := Finset.mem_inter.1 hx
        refine Finset.mem_inter.2 ⟨hxS, ?_⟩
        obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.1 (hSR hxS)
        by_cases hji : j = i
        · exact hji ▸ hxj
        · exact absurd hxe (Finset.disjoint_left.1 (D.edges_disjoint hji) (hsub j hxj))
      · obtain ⟨hxS, hxA⟩ := Finset.mem_inter.1 hx
        exact Finset.mem_inter.2 ⟨hxS, hsub i hxA⟩
    rw [hSi]
    by_cases hpen : D.IsPendant i
    · exact le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq (hcard1 i hpen))
    · exact hS1 (A i) (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hpen⟩, rfl⟩)
  · -- |R| + π = 2k
    rw [Finset.card_biUnion (fun i _ j _ hij =>
      Finset.disjoint_of_subset_left (hsub i)
        (Finset.disjoint_of_subset_right (hsub j) (D.edges_disjoint hij))),
      EarDecomposition.numPendant, Finset.card_filter, ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin D.k, #(A i) + (if D.IsPendant i then 1 else 0) = 2 := by
      intro i
      by_cases hpen : D.IsPendant i
      · simp [hpen, hcard1 i hpen]
      · simp [hpen, (hcard2 i hpen).1]
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    simp [Finset.sum_const, Finset.card_univ, Nat.mul_comm]

end Pairing

section Main

variable {G : Graph V E}

/-- Lemma 28, p. 21: a 2-vertex-connected graph G with an ear-decomposition in which all ears are
nontrivial has a tour of cardinality at most 4/3 (|V(G)| − 1) + 2/3 π, where π is the number of
pendant ears. -/
theorem lemma_28 (G : Graph V E) (hG : G.IsTwoVertexConnected) (D : EarDecomposition G)
    (hD : ∀ i, (D.ear i).IsNontrivial) :
    ∃ F : Finset (E × Fin 2), G.IsTour F ∧
      (#F : ℝ) ≤ 4 / 3 * ((Fintype.card V : ℝ) - 1) + 2 / 3 * (D.numPendant : ℝ) := by
  obtain ⟨R, Pairs, hRP, hcount⟩ := D.exists_removable_pairing hD
  obtain ⟨F, hF, hbound⟩ := theorem_27 G hG R Pairs hRP
  refine ⟨F, hF, hbound.trans (le_of_eq ?_)⟩
  have hE : (Fintype.card E : ℝ) + 1 = (Fintype.card V : ℝ) + (D.k : ℝ) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) D.card_E_add_one
  have hR : (#R : ℝ) + (D.numPendant : ℝ) = 2 * (D.k : ℝ) := by exact_mod_cast hcount
  linarith

end Main

end NicerEars.TSP

open Finset NicerEars.TSP

theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : NicerEars.TSP.Graph V E) (hG : G.IsTwoVertexConnected)
    (D : NicerEars.TSP.EarDecomposition G) (hD : ∀ i, (D.ear i).IsNontrivial) :
    ∃ F : Finset (E × Fin 2), G.IsTour F ∧
      (#F : ℝ) ≤ 4 / 3 * ((Fintype.card V : ℝ) - 1) + 2 / 3 * (D.numPendant : ℝ) :=
  NicerEars.TSP.lemma_28 G hG D hD
