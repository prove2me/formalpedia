-- Prove2me | solution 1 for CircStability.Main.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T12:55:31.761431+00:00
-- url     : https://prove2.me/submissions/16ce4591-1ef2-4334-84c2-3cac59cc5a7f

import Mathlib
import Definitions.hex_96.hex_b4.Def_CircStability_Main_Setting
import Definitions.hex_d2.hex_d0.Def_CircStability_Main_Closure

set_option autoImplicit false
open Finset SimpleGraph

namespace CS26
open CircStability.Main

variable {V : Type*}

def PL (H : SimpleGraph V) (x y : V) (L : List V) : Prop :=
  L.Nodup ∧ L.IsChain H.Adj ∧ L.head? = some x ∧ L.getLast? = some y

theorem walk_to_list {H : SimpleGraph V} {x y : V} (p : H.Walk x y) (hp : p.IsPath) :
    PL H x y p.support ∧ p.support.length = p.length + 1 := by
  refine ⟨⟨(Walk.isPath_def p).1 hp, p.isChain_adj_support, ?_, ?_⟩, p.length_support⟩
  · rw [Walk.support_eq_cons]; rfl
  · rw [List.getLast?_eq_getLast (p.support_ne_nil), p.getLast_support]

theorem exists_walk_of_chain {H : SimpleGraph V} :
    ∀ (L : List V) (a : V), (a :: L).IsChain H.Adj →
      ∃ (b : V) (p : H.Walk a b), p.support = a :: L := by
  intro L
  induction L with
  | nil => intro a _; exact ⟨a, Walk.nil, rfl⟩
  | cons c L ih =>
    intro a h
    rw [List.isChain_cons_cons] at h
    obtain ⟨b, q, hq⟩ := ih c h.2
    exact ⟨b, Walk.cons h.1 q, by simp [hq]⟩

theorem list_to_walk {H : SimpleGraph V} {x y : V} {L : List V} (h : PL H x y L) :
    ∃ q : H.Walk x y, q.IsPath ∧ q.length + 1 = L.length := by
  obtain ⟨hnd, hc, hx, hy⟩ := h
  cases L with
  | nil => simp at hx
  | cons a L' =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    obtain ⟨b, p, hp⟩ := exists_walk_of_chain L' a hc
    have hb : b = y := by
      have h1 := p.getLast_support
      have h2 : (a :: L').getLast? = some b := by
        rw [← hp, List.getLast?_eq_getLast p.support_ne_nil, h1]
      rw [h2] at hy
      exact Option.some.inj hy
    subst hb
    refine ⟨p, (Walk.isPath_def p).2 (by rw [hp]; exact hnd), ?_⟩
    rw [← p.length_support, hp]

theorem count [DecidableEq V] (l : List V) (hnd : l.Nodup) (P Q : V → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hno : ∀ j (h : j + 1 < l.length), ¬ (P l[j] ∧ Q l[j+1])) :
    (l.toFinset.filter (fun a => P a ∧ l.getLast? ≠ some a)).card +
      (l.toFinset.filter (fun b => Q b ∧ l.head? ≠ some b)).card ≤ l.length - 1 := by
  set A' := (range (l.length - 1)).filter (fun j => ∃ h : j < l.length, P l[j]) with hA'
  set B' := (range (l.length - 1)).filter (fun j => ∃ h : j + 1 < l.length, Q l[j+1]) with hB'
  have h1 : (l.toFinset.filter (fun a => P a ∧ l.getLast? ≠ some a)).card ≤ A'.card := by
    refine Finset.card_le_card_of_injOn (fun a => l.idxOf a) ?_ ?_
    · intro a ha
      simp only [coe_filter, List.mem_toFinset, Set.mem_setOf_eq] at ha
      obtain ⟨hmem, hP, hlast⟩ := ha
      have hlt := List.idxOf_lt_length_of_mem hmem
      have hget := List.getElem_idxOf hlt
      simp only [hA', coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨?_, hlt, by rw [hget]; exact hP⟩
      by_contra hge
      apply hlast
      rw [List.getLast?_eq_getElem?]
      have : l.idxOf a = l.length - 1 := by omega
      rw [← this, List.getElem?_eq_getElem hlt, hget]
    · intro a ha b hb hab
      simp only [coe_filter, List.mem_toFinset, Set.mem_setOf_eq] at ha hb
      have ha' := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha.1)
      have hb' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb.1)
      simp only at hab
      rw [← ha', ← hb']
      simp only [hab]
  have h2 : (l.toFinset.filter (fun b => Q b ∧ l.head? ≠ some b)).card ≤ B'.card := by
    refine Finset.card_le_card_of_injOn (fun a => l.idxOf a - 1) ?_ ?_
    · intro a ha
      simp only [coe_filter, List.mem_toFinset, Set.mem_setOf_eq] at ha
      obtain ⟨hmem, hQ, hhead⟩ := ha
      have hlt := List.idxOf_lt_length_of_mem hmem
      have hget := List.getElem_idxOf hlt
      have hpos : 1 ≤ l.idxOf a := by
        by_contra h0
        apply hhead
        rw [List.head?_eq_getElem?]
        have : l.idxOf a = 0 := by omega
        rw [← this, List.getElem?_eq_getElem hlt, hget]
      simp only [hB', coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      have e : l.idxOf a - 1 + 1 = l.idxOf a := by omega
      refine ⟨by omega, by rw [e]; exact hlt, ?_⟩
      simp only [e, hget]
      exact hQ
    · intro a ha b hb hab
      simp only [coe_filter, List.mem_toFinset, Set.mem_setOf_eq] at ha hb
      have hpa : 1 ≤ l.idxOf a := by
        by_contra h0
        apply ha.2.2
        rw [List.head?_eq_getElem?]
        have : l.idxOf a = 0 := by omega
        rw [← this, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ha.1),
          List.getElem_idxOf]
      have hpb : 1 ≤ l.idxOf b := by
        by_contra h0
        apply hb.2.2
        rw [List.head?_eq_getElem?]
        have : l.idxOf b = 0 := by omega
        rw [← this, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hb.1),
          List.getElem_idxOf]
      have ha' := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha.1)
      have hb' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb.1)
      simp only at hab
      have : l.idxOf a = l.idxOf b := by omega
      rw [← ha', ← hb']
      simp only [this]
  have hdisj : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    obtain ⟨_, _, hP⟩ := Finset.mem_filter.1 hjA
    obtain ⟨_, hj1, hQ⟩ := Finset.mem_filter.1 hjB
    exact hno j hj1 ⟨hP, hQ⟩
  have hU : (A' ∪ B').card ≤ l.length - 1 := by
    calc (A' ∪ B').card ≤ (range (l.length - 1)).card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
      _ = l.length - 1 := Finset.card_range _
  rw [Finset.card_union_of_disjoint hdisj] at hU
  omega

theorem split {H : SimpleGraph V} {u v : V} :
    ∀ (L : List V), L.Nodup → L.IsChain (H ⊔ edge u v).Adj →
      L.IsChain H.Adj ∨ ∃ L1 L2 : List V, L = L1 ++ L2 ∧ L1.IsChain H.Adj ∧
        L2.IsChain H.Adj ∧ ((L1.getLast? = some u ∧ L2.head? = some v) ∨
          (L1.getLast? = some v ∧ L2.head? = some u)) := by
  intro L
  induction L with
  | nil => intro _ _; exact Or.inl List.IsChain.nil
  | cons a L ih =>
    intro hnd hc
    rw [List.nodup_cons] at hnd
    rw [List.isChain_cons] at hc
    rcases ih hnd.2 hc.2 with hL | ⟨L1, L2, hLe, h1, h2, hj⟩
    · by_cases hh : ∀ b ∈ L.head?, H.Adj a b
      · exact Or.inl (List.isChain_cons.2 ⟨hh, hL⟩)
      · push_neg at hh
        obtain ⟨b, hb, hnab⟩ := hh
        have hab := hc.1 b hb
        rw [sup_adj, edge_adj] at hab
        rcases hab with hab | ⟨hab, _⟩
        · exact absurd hab hnab
        · right
          refine ⟨[a], L, rfl, List.isChain_singleton a, hL, ?_⟩
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, hb⟩
          · exact Or.inr ⟨rfl, hb⟩
    · have hL1ne : L1 ≠ [] := by
        intro h; subst h; rcases hj with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
      by_cases hh : ∀ b ∈ L.head?, H.Adj a b
      · right
        refine ⟨a :: L1, L2, by rw [hLe]; rfl, ?_, h2, ?_⟩
        · refine List.isChain_cons.2 ⟨?_, h1⟩
          intro b hb
          apply hh b
          rw [hLe, List.head?_append]
          rw [Option.mem_def] at hb ⊢
          rw [hb]; rfl
        · have e : (a :: L1).getLast? = L1.getLast? := by
            rw [List.getLast?_cons, List.getLast?_eq_some_getLast hL1ne]
            rfl
          rw [e]; exact hj
      · exfalso
        push_neg at hh
        obtain ⟨b, hb, hnab⟩ := hh
        have hab := hc.1 b hb
        rw [sup_adj, edge_adj] at hab
        rcases hab with hab | ⟨hab, _⟩
        · exact hnab hab
        · have hu : u ∈ L := by
            rw [hLe]
            rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact List.mem_append_left _ (List.mem_of_getLast? h1')
            · exact List.mem_append_right _ (List.mem_of_head? h2')
          have hv : v ∈ L := by
            rw [hLe]
            rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact List.mem_append_right _ (List.mem_of_head? h2')
            · exact List.mem_append_left _ (List.mem_of_getLast? h1')
          rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hnd.1 hu
          · exact hnd.1 hv


theorem head_app (M L : List V) (hM : M ≠ []) : (M ++ L).head? = M.head? := by
  obtain ⟨a, M', rfl⟩ := List.exists_cons_of_ne_nil hM
  rfl

theorem last_app (M L : List V) (hL : L ≠ []) : (M ++ L).getLast? = L.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast hL]
  rfl

open Classical in
theorem core [Fintype V] [DecidableEq V] (H : SimpleGraph V) (u v : V) (huv : u ≠ v)
    (hna : ¬ H.Adj u v) (hdeg : Fintype.card V + 1 ≤ H.degree u + H.degree v)
    (L1 L2 : List V) (hnd : (L1 ++ L2).Nodup) (h1 : L1.IsChain H.Adj) (h2 : L2.IsChain H.Adj)
    (hl1 : L1.getLast? = some u) (hl2 : L2.head? = some v) :
    ∃ L' : List V, L'.Nodup ∧ L'.IsChain H.Adj ∧ L'.head? = L1.head? ∧
      L'.getLast? = L2.getLast? ∧ (L1 ++ L2).length ≤ L'.length := by
  have hL1 : L1 ≠ [] := by rintro rfl; simp at hl1
  have hL2 : L2 ≠ [] := by rintro rfl; simp at hl2
  by_contra hcon
  have key : ∀ L' : List V, L'.Nodup → L'.IsChain H.Adj → L'.head? = L1.head? →
      L'.getLast? = L2.getLast? → (L1 ++ L2).length ≤ L'.length → False :=
    fun L' a b c d e => hcon ⟨L', a, b, c, d, e⟩
  -- no common neighbour off the path
  have hoff : ∀ z, z ∉ L1 ++ L2 → H.Adj u z → ¬ H.Adj v z := by
    intro z hz hu hv
    apply key (L1 ++ z :: L2)
    · exact List.perm_middle.nodup_iff.2 (List.nodup_cons.2 ⟨hz, hnd⟩)
    · rw [List.isChain_append]
      refine ⟨h1, List.isChain_cons.2 ⟨?_, h2⟩, ?_⟩
      · intro b hb
        rw [hl2, Option.mem_def, Option.some.injEq] at hb
        subst hb; exact hv.symm
      · intro a ha b hb
        rw [hl1, Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hu
    · exact head_app _ _ hL1
    · rw [last_app _ _ (List.cons_ne_nil _ _)]
      obtain ⟨b, L2', rfl⟩ := List.exists_cons_of_ne_nil hL2
      rw [List.getLast?_cons_cons]
    · simp
  -- no crossing in L1
  have hc1 : ∀ j (h : j + 1 < L1.length), ¬ (H.Adj u L1[j] ∧ H.Adj v L1[j+1]) := by
    rintro j hj ⟨hu, hv⟩
    have hMN : L1.take (j+1) ++ L1.drop (j+1) = L1 := List.take_append_drop _ _
    have hNne : L1.drop (j+1) ≠ [] := by
      intro h; rw [List.drop_eq_nil_iff] at h; omega
    have hMne : L1.take (j+1) ≠ [] := by
      intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h <;> simp_all
    have hMlast : (L1.take (j+1)).getLast? = some L1[j] := by
      rw [List.getLast?_take]; simp [List.getElem?_eq_getElem (show j < L1.length by omega)]
    have hNhead : (L1.drop (j+1)).head? = some L1[j+1] := by
      rw [List.head?_drop, List.getElem?_eq_getElem hj]
    have hNlast : (L1.drop (j+1)).getLast? = some u := by
      rw [← hl1]; conv_rhs => rw [← hMN]
      rw [last_app _ _ hNne]
    have hperm : List.Perm (L1.take (j+1) ++ (L1.drop (j+1)).reverse ++ L2) (L1 ++ L2) := by
      conv_rhs => rw [← hMN]
      exact ((List.reverse_perm _).append_left _).append_right _
    have hM : (L1.take (j+1)).IsChain H.Adj := h1.infix (List.take_prefix _ _).isInfix
    have hN : (L1.drop (j+1)).IsChain H.Adj := h1.infix (List.drop_suffix _ _).isInfix
    have hNr : (L1.drop (j+1)).reverse.IsChain H.Adj :=
      List.isChain_reverse.2 (hN.imp (fun a b h => h.symm))
    apply key (L1.take (j+1) ++ (L1.drop (j+1)).reverse ++ L2)
    · exact hperm.nodup_iff.2 hnd
    · rw [List.isChain_append, List.isChain_append]
      refine ⟨⟨hM, hNr, ?_⟩, h2, ?_⟩
      · intro a ha b hb
        rw [hMlast, Option.mem_def, Option.some.injEq] at ha
        rw [List.head?_reverse, hNlast, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hu.symm
      · intro a ha b hb
        rw [last_app _ _ (by simpa using hNne), List.getLast?_reverse, hNhead,
          Option.mem_def, Option.some.injEq] at ha
        rw [hl2, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hv.symm
    · rw [head_app _ _ (by simp [hMne]), head_app _ _ hMne]
      conv_rhs => rw [← hMN]
      rw [head_app _ _ hMne]
    · exact last_app _ _ hL2
    · exact hperm.length_eq.ge
  -- no crossing in L2
  have hc2 : ∀ j (h : j + 1 < L2.length), ¬ (H.Adj u L2[j] ∧ H.Adj v L2[j+1]) := by
    rintro j hj ⟨hu, hv⟩
    have hMN : L2.take (j+1) ++ L2.drop (j+1) = L2 := List.take_append_drop _ _
    have hNne : L2.drop (j+1) ≠ [] := by
      intro h; rw [List.drop_eq_nil_iff] at h; omega
    have hMne : L2.take (j+1) ≠ [] := by
      intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h <;> simp_all
    have hMlast : (L2.take (j+1)).getLast? = some L2[j] := by
      rw [List.getLast?_take]; simp [List.getElem?_eq_getElem (show j < L2.length by omega)]
    have hMhead : (L2.take (j+1)).head? = some v := by
      rw [← hl2]; conv_rhs => rw [← hMN]
      rw [head_app _ _ hMne]
    have hNhead : (L2.drop (j+1)).head? = some L2[j+1] := by
      rw [List.head?_drop, List.getElem?_eq_getElem hj]
    have hperm : List.Perm (L1 ++ (L2.take (j+1)).reverse ++ L2.drop (j+1)) (L1 ++ L2) := by
      conv_rhs => rw [← hMN, ← List.append_assoc]
      exact ((List.reverse_perm _).append_left _).append_right _
    have hM : (L2.take (j+1)).IsChain H.Adj := h2.infix (List.take_prefix _ _).isInfix
    have hN : (L2.drop (j+1)).IsChain H.Adj := h2.infix (List.drop_suffix _ _).isInfix
    have hMr : (L2.take (j+1)).reverse.IsChain H.Adj :=
      List.isChain_reverse.2 (hM.imp (fun a b h => h.symm))
    apply key (L1 ++ (L2.take (j+1)).reverse ++ L2.drop (j+1))
    · exact hperm.nodup_iff.2 hnd
    · rw [List.isChain_append, List.isChain_append]
      refine ⟨⟨h1, hMr, ?_⟩, hN, ?_⟩
      · intro a ha b hb
        rw [hl1, Option.mem_def, Option.some.injEq] at ha
        rw [List.head?_reverse, hMlast, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hu
      · intro a ha b hb
        rw [last_app _ _ (by simpa using hMne), List.getLast?_reverse, hMhead,
          Option.mem_def, Option.some.injEq] at ha
        rw [hNhead, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hv
    · rw [List.append_assoc, head_app _ _ hL1]
    · rw [last_app _ _ hNne]
      conv_rhs => rw [← hMN]
      rw [last_app _ _ hNne]
    · exact hperm.length_eq.ge
  -- counting
  have cnt1 := count L1 (List.Nodup.of_append_left hnd) (H.Adj u) (H.Adj v) hc1
  have cnt2 := count L2 (List.Nodup.of_append_right hnd) (H.Adj u) (H.Adj v) hc2
  set S := (L1 ++ L2).toFinset with hSdef
  have hS : S.card = L1.length + L2.length := by
    rw [hSdef, List.toFinset_card_of_nodup hnd, List.length_append]
  have hSV : S.card ≤ Fintype.card V := Finset.card_le_univ _
  have hl1pos : 1 ≤ L1.length := List.length_pos_iff.2 hL1
  have hl2pos : 1 ≤ L2.length := List.length_pos_iff.2 hL2
  set Nu := H.neighborFinset u
  set Nv := H.neighborFinset v
  have hdu : H.degree u = Nu.card := (card_neighborFinset_eq_degree H u).symm
  have hdv : H.degree v = Nv.card := (card_neighborFinset_eq_degree H v).symm
  have hoffc : (Nu \ S).card + (Nv \ S).card ≤ Fintype.card V - S.card := by
    rw [← Finset.card_union_of_disjoint]
    · calc _ ≤ (univ \ S).card := Finset.card_le_card (by
            intro z hz
            simp only [Finset.mem_union, Finset.mem_sdiff] at hz
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
            rcases hz with hz | hz
            · exact hz.2
            · exact hz.2)
        _ = _ := Finset.card_univ_diff _
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_sdiff, Nu, Nv, mem_neighborFinset, hSdef, List.mem_toFinset] at hz1 hz2
      exact hoff z hz1.2 hz1.1 hz2.1
  have honu : (Nu ∩ S).card ≤
      (L1.toFinset.filter (fun a => H.Adj u a ∧ L1.getLast? ≠ some a)).card +
      (L2.toFinset.filter (fun a => H.Adj u a ∧ L2.getLast? ≠ some a)).card + 1 := by
    have hsub : Nu ∩ S ⊆ (L1.toFinset.filter (fun a => H.Adj u a ∧ L1.getLast? ≠ some a)) ∪
        (L2.toFinset.filter (fun a => H.Adj u a ∧ L2.getLast? ≠ some a)) ∪
        (L2.toFinset.filter (fun a => L2.getLast? = some a)) := by
      intro a ha
      simp only [Finset.mem_inter, Nu, mem_neighborFinset, hSdef, List.mem_toFinset,
        List.mem_append] at ha
      obtain ⟨hua, hmem⟩ := ha
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      rcases hmem with hm | hm
      · left; left
        refine ⟨hm, hua, ?_⟩
        rw [hl1]; intro h; exact H.ne_of_adj hua (Option.some.inj h)
      · by_cases hla : L2.getLast? = some a
        · right; exact ⟨hm, hla⟩
        · left; right; exact ⟨hm, hua, hla⟩
    have hone : (L2.toFinset.filter (fun a => L2.getLast? = some a)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact Option.some.inj (ha.2.symm.trans hb.2)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := by
        have := Finset.card_union_le
          (L1.toFinset.filter (fun a => H.Adj u a ∧ L1.getLast? ≠ some a))
          (L2.toFinset.filter (fun a => H.Adj u a ∧ L2.getLast? ≠ some a))
        omega
  have honv : (Nv ∩ S).card ≤
      (L1.toFinset.filter (fun b => H.Adj v b ∧ L1.head? ≠ some b)).card +
      (L2.toFinset.filter (fun b => H.Adj v b ∧ L2.head? ≠ some b)).card + 1 := by
    have hsub : Nv ∩ S ⊆ (L1.toFinset.filter (fun b => H.Adj v b ∧ L1.head? ≠ some b)) ∪
        (L2.toFinset.filter (fun b => H.Adj v b ∧ L2.head? ≠ some b)) ∪
        (L1.toFinset.filter (fun b => L1.head? = some b)) := by
      intro b hb
      simp only [Finset.mem_inter, Nv, mem_neighborFinset, hSdef, List.mem_toFinset,
        List.mem_append] at hb
      obtain ⟨hvb, hmem⟩ := hb
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      rcases hmem with hm | hm
      · by_cases hhb : L1.head? = some b
        · right; exact ⟨hm, hhb⟩
        · left; left; exact ⟨hm, hvb, hhb⟩
      · left; right
        refine ⟨hm, hvb, ?_⟩
        rw [hl2]; intro h; exact H.ne_of_adj hvb (Option.some.inj h)
    have hone : (L1.toFinset.filter (fun b => L1.head? = some b)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact Option.some.inj (ha.2.symm.trans hb.2)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := by
        have := Finset.card_union_le
          (L1.toFinset.filter (fun b => H.Adj v b ∧ L1.head? ≠ some b))
          (L2.toFinset.filter (fun b => H.Adj v b ∧ L2.head? ≠ some b))
        omega
  have e1 := Finset.card_inter_add_card_sdiff Nu S
  have e2 := Finset.card_inter_add_card_sdiff Nv S
  omega

def Good (G H : SimpleGraph V) : Prop :=
  ∀ x y L, PL H x y L → ∃ L', PL G x y L' ∧ L.length ≤ L'.length

open Classical in
theorem step [Fintype V] [DecidableEq V] (G H : SimpleGraph V) (hg : Good G H) (u v : V)
    (huv : u ≠ v) (hna : ¬ H.Adj u v) (hdeg : Fintype.card V + 1 ≤ H.degree u + H.degree v) :
    Good G (H ⊔ edge u v) := by
  intro x y L hPL
  obtain ⟨hnd, hc, hx, hy⟩ := hPL
  rcases split L hnd hc with hL | ⟨L1, L2, rfl, h1, h2, hj⟩
  · exact hg x y L ⟨hnd, hL, hx, hy⟩
  · have hL1 : L1 ≠ [] := by
      rintro rfl; rcases hj with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    have hL2 : L2 ≠ [] := by
      rintro rfl; rcases hj with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
    obtain ⟨L', hn', hc', hh', hl', hlen⟩ : ∃ L' : List V, L'.Nodup ∧ L'.IsChain H.Adj ∧
        L'.head? = L1.head? ∧ L'.getLast? = L2.getLast? ∧ (L1 ++ L2).length ≤ L'.length := by
      rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact core H u v huv hna hdeg L1 L2 hnd h1 h2 ha hb
      · exact core H v u huv.symm (fun h => hna h.symm) (by omega)
          L1 L2 hnd h1 h2 ha hb
    obtain ⟨L'', hPL, hlen2⟩ := hg x y L' ⟨hn', hc',
      by rw [hh', ← head_app _ _ hL1]; exact hx, by rw [hl', ← last_app _ _ hL2]; exact hy⟩
    exact ⟨L'', hPL, le_trans hlen hlen2⟩

theorem main {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) (hn : Fintype.card V = n)
    (G : SimpleGraph V) (x y : V) (p : (kClosure (n + 1) G).Walk x y) (hp : p.IsPath) :
    ∃ q : G.Walk x y, q.IsPath ∧ p.length ≤ q.length := by
  classical
  subst hn
  haveI : Finite (SimpleGraph V) :=
    Finite.of_injective (fun H : SimpleGraph V => H.Adj) (fun _ _ h => SimpleGraph.ext h)
  let s : Set (SimpleGraph V) := {H | G ≤ H ∧ Good G H}
  have hs : s.Finite := Set.toFinite _
  have hne : s.Nonempty := ⟨G, le_rfl, fun x y L h => ⟨L, h, le_rfl⟩⟩
  obtain ⟨H, hH⟩ := hs.exists_maximal hne
  have hHs : G ≤ H ∧ Good G H := hH.prop
  have hclosed : IsKClosed (Fintype.card V + 1) H := by
    intro u v huv hna
    by_contra hlt
    push_neg at hlt
    have hmem : H ⊔ edge u v ∈ s :=
      ⟨le_trans hHs.1 le_sup_left, step G H hHs.2 u v huv hna hlt⟩
    have hle := hH.2 hmem le_sup_left
    apply hna
    exact hle (by rw [sup_adj, edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
  have hKle : kClosure (Fintype.card V + 1) G ≤ H := sInf_le ⟨hHs.1, hclosed⟩
  obtain ⟨hPL, hlen⟩ := walk_to_list p hp
  have hPLH : PL H x y p.support :=
    ⟨hPL.1, hPL.2.1.imp (fun a b h => hKle h), hPL.2.2⟩
  obtain ⟨L', hPL', hlen'⟩ := hHs.2 x y _ hPLH
  obtain ⟨q, hq, hql⟩ := list_to_walk hPL'
  exact ⟨q, hq, by omega⟩

end CS26

open CircStability.Main in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) (hn : Fintype.card V = n)
    (G : SimpleGraph V) (x y : V) (p : (kClosure (n + 1) G).Walk x y) (hp : p.IsPath) :
    ∃ q : G.Walk x y, q.IsPath ∧ p.length ≤ q.length :=
  CS26.main n hn G x y p hp

#print axioms solution
