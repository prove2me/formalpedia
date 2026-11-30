-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.ExGrid.lstep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:18.388161+00:00
-- url     : https://prove2.me/submissions/f11dff74-1cd3-4bc9-b676-4869227ed07f

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_54.hex_22.Def_RobertsonSeymour1986_GM5_grid
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs
import Theorems.hex_e8.hex_47.Thm_RobertsonSeymour1986_GM5_ExGrid_gridcase

open RobertsonSeymour1986.GM5 RobertsonSeymour1986.GM5.ExGrid

namespace ExGrid_lstep_aux

theorem sum_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem sum_map_const {α : Type} (l : List α) (k : ℕ) :
    (l.map (fun _ => k)).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem countP_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp [Nat.add_comm]

theorem dc {α β : Type} (A : List α) (B : List β) (R : α → β → Bool) :
    (B.map (fun q => A.countP (fun x => R x q))).sum = (A.map (fun x => B.countP (R x))).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    rw [List.sum_map_add, ih, countP_eq_sum B (R a)]
    ring

theorem lemma6 {α β : Type} (A : List α) (B : List β) (R : α → β → Bool) (t b : ℕ)
    (hB : B.length = b) (hbt : 2 * t ≤ b)
    (hA : ∀ a ∈ A, 4 * t * B.countP (R a) < b) :
    ∃ Hs : List β, Hs.Sublist B ∧ Hs.length = t ∧ ∃ Vs : List α, Vs.Sublist A ∧
      A.length ≤ 2 * Vs.length ∧ ∀ v ∈ Vs, ∀ h ∈ Hs, R v h = false := by
  set a := A.length
  let deg : β → ℕ := fun q => A.countP (fun x => R x q)
  let heavy : β → Bool := fun q => decide (a < 2 * t * deg q)
  -- total count
  have hE : 4 * t * (B.map deg).sum ≤ a * (b - 1) := by
    rw [dc]
    rw [← List.sum_map_mul_left]
    calc (A.map (fun x => 4 * t * B.countP (R x))).sum ≤ (A.map (fun _ => b - 1)).sum :=
          sum_map_le _ _ _ (fun x hx => by have := hA x hx; omega)
      _ = a * (b - 1) := sum_map_const _ _
  have hH : 2 * a * B.countP heavy ≤ 4 * t * (B.map deg).sum := by
    rw [countP_eq_sum, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    apply sum_map_le
    intro q _
    by_cases hq : heavy q = true
    · simp only [hq, if_true]
      simp only [heavy, decide_eq_true_eq] at hq
      nlinarith
    · simp only [Bool.not_eq_true] at hq
      simp [hq]
  have hlight : t ≤ B.countP (fun q => !heavy q) := by
    have h1 := List.length_eq_countP_add_countP heavy (l := B)
    have h2 : B.countP (fun q => decide ¬heavy q = true) = B.countP (fun q => !heavy q) := by
      congr 1; funext q; cases heavy q <;> rfl
    rw [h2] at h1
    by_cases ha0 : a = 0
    · have : B.countP heavy = 0 := by
        rw [List.countP_eq_zero]
        intro q _
        have hA0 : A = [] := List.length_eq_zero_iff.1 ha0
        simp [heavy, deg, hA0]
      omega
    · have : 2 * B.countP heavy ≤ b - 1 := by
        have h3 : 2 * a * B.countP heavy ≤ a * (b - 1) := le_trans hH hE
        have h4 : a * (2 * B.countP heavy) ≤ a * (b - 1) := by nlinarith
        exact Nat.le_of_mul_le_mul_left h4 (Nat.pos_of_ne_zero ha0)
      omega
  set Hs := (B.filter (fun q => !heavy q)).take t with hHs
  have hHsub : Hs.Sublist B := (List.take_sublist _ _).trans List.filter_sublist
  have hHlen : Hs.length = t := by
    rw [hHs, List.length_take, ← List.countP_eq_length_filter]; omega
  have hHlight : ∀ q ∈ Hs, 2 * t * deg q ≤ a := by
    intro q hq
    have := List.mem_of_mem_take hq
    rw [List.mem_filter] at this
    have h := this.2
    simp only [heavy, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
    exact h
  refine ⟨Hs, hHsub, hHlen, A.filter (fun x => Hs.all (fun h => !R x h)), List.filter_sublist, ?_, ?_⟩
  · -- counting
    have hsplit := List.length_eq_countP_add_countP (fun x => Hs.all (fun h => !R x h)) (l := A)
    rw [List.countP_eq_length_filter] at hsplit
    have hbad : A.countP (fun x => decide ¬(Hs.all (fun h => !R x h)) = true) ≤
        (Hs.map deg).sum := by
      rw [dc, countP_eq_sum]
      apply sum_map_le
      intro x _
      split
      · rename_i hx
        simp only [decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', not_forall] at hx
        obtain ⟨h, hh, hR⟩ := hx
        simp only [Bool.not_eq_false] at hR
        exact List.countP_pos_iff.2 ⟨h, hh, hR⟩
      · exact Nat.zero_le _
    have hsum : 2 * (Hs.map deg).sum ≤ a := by
      by_cases ht : t = 0
      · have : Hs = [] := List.length_eq_zero_iff.1 (by omega)
        rw [this]; simp
      · have h1 : (Hs.map (fun q => 2 * t * deg q)).sum ≤ (Hs.map (fun _ => a)).sum :=
          sum_map_le _ _ _ hHlight
        rw [sum_map_const, hHlen, List.sum_map_mul_left] at h1
        have : t * (2 * (Hs.map deg).sum) ≤ t * a := by nlinarith
        exact Nat.le_of_mul_le_mul_left this (Nat.pos_of_ne_zero ht)
    omega
  · intro v hv h hh
    rw [List.mem_filter, List.all_eq_true] at hv
    have := hv.2 h hh
    simpa using this


theorem chain_edges {V : Type} {H : SimpleGraph V} {p : List V} (hc : List.IsChain H.Adj p)
    {e : Sym2 V} (he : e ∈ (p.zip p.tail).map (fun xy => s(xy.1, xy.2))) : e ∈ H.edgeSet := by
  induction p with
  | nil => simp at he
  | cons a l ih =>
    cases l with
    | nil => simp at he
    | cons b l =>
      rw [List.isChain_cons_cons] at hc
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.mem_cons] at he
      rcases he with he | he
      · rw [he]; exact hc.1
      · exact ih hc.2 (by simpa using he)

theorem pathsGraph_le {V : Type} {G : SimpleGraph V} {L : List (List V)}
    (h : ∀ p ∈ L, List.IsChain G.Adj p) : pathsGraph L ≤ G := by
  intro x y hxy
  rw [pathsGraph, SimpleGraph.fromEdgeSet_adj] at hxy
  obtain ⟨⟨p, hp, he⟩, _⟩ := hxy
  exact chain_edges (h p hp) he

theorem linkage_mono {V : Type} {H G : SimpleGraph V} (hHG : H ≤ G) {C S T : Finset V}
    {L : List (List V)} (h : IsLinkage H C S T L) : IsLinkage G C S T L := by
  refine ⟨fun p hp => ?_, h.2⟩
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h.1 p hp
  exact ⟨⟨h1, h2, h3.imp (fun a b hab => hHG hab)⟩, h4, h5, h6⟩

theorem linkage_sublist {V : Type} {G : SimpleGraph V} {C S T : Finset V}
    {L L' : List (List V)} (hs : L'.Sublist L) (h : IsLinkage G C S T L) :
    IsLinkage G C S T L' :=
  ⟨fun p hp => h.1 p (hs.subset hp), h.2.sublist hs⟩

theorem edgesL_sub {V : Type} {H : SimpleGraph V} {C S T : Finset V} {L : List (List V)}
    (h : IsLinkage H C S T L) : edgesL L ⊆ H.edgeSet := by
  intro e ⟨p, hp, he⟩
  exact chain_edges (h.1 p hp).1.2.2 he

theorem crit_exists {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C S T : Finset V) (P : List (List V)) (hP : ∀ p ∈ P, List.IsChain G.Adj p)
    (Q : List (List V)) (hQ : IsLinkage G C S T Q) (b : ℕ) (hb : b ≤ Q.length) :
    ∃ Q' : List (List V), Q'.length = b ∧ IsLinkage G C S T Q' ∧
      ∀ e ∈ edgesL Q', e ∉ edgesL P → ¬ ∃ L : List (List V), L.length = Q'.length ∧
        IsLinkage ((pathsGraph (P ++ Q')).deleteEdges {e}) C S T L := by
  classical
  let μ : List (List V) → ℕ := fun Q' => (edgesL Q' \ edgesL P).ncard
  let pred : ℕ → Prop := fun n => ∃ Q' : List (List V), Q'.length = b ∧ IsLinkage G C S T Q' ∧ μ Q' = n
  have hex : ∃ n, pred n := ⟨_, Q.take b, by simp; omega,
    linkage_sublist (List.take_sublist _ _) hQ, rfl⟩
  obtain ⟨Q', hQ'len, hQ'lk, hQ'μ⟩ := Nat.find_spec hex
  refine ⟨Q', hQ'len, hQ'lk, ?_⟩
  rintro e he heP ⟨L, hLlen, hLlk⟩
  have hK : pathsGraph (P ++ Q') ≤ G := by
    apply pathsGraph_le
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hP p hp
    · exact (hQ'lk.1 p hp).1.2.2
  have hLG : IsLinkage G C S T L :=
    linkage_mono (le_trans (SimpleGraph.deleteEdges_le _) hK) hLlk
  have hsub : edgesL L \ edgesL P ⊆ (edgesL Q' \ edgesL P) \ {e} := by
    intro x ⟨hxL, hxP⟩
    have hx := edgesL_sub hLlk hxL
    rw [SimpleGraph.edgeSet_deleteEdges, pathsGraph, SimpleGraph.edgeSet_fromEdgeSet] at hx
    obtain ⟨⟨⟨p, hp, hxp⟩, _⟩, hxe⟩ := hx
    refine ⟨⟨?_, hxP⟩, hxe⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact absurd ⟨p, hp, hxp⟩ hxP
    · exact ⟨p, hp, hxp⟩
  have hlt : μ L < μ Q' := by
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    exact hsub.trans_ssubset (Set.sdiff_singleton_ssubset.2 ⟨he, heP⟩)
  have hmin := Nat.find_min' hex ⟨L, by rw [hLlen, hQ'len], hLG, rfl⟩
  omega

theorem length_le_sum_countP {α ι : Type} [Fintype ι] (P : List α) (g : ι → α → Bool)
    (h : ∀ p ∈ P, ∃ i, g i p = true) : P.length ≤ ∑ i, P.countP (g i) := by
  induction P with
  | nil => simp
  | cons a P ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, List.length_cons]
    have h1 := ih (fun p hp => h p (by simp [hp]))
    obtain ⟨i, hi⟩ := h a (by simp)
    have h2 : (if g i a = true then 1 else 0) ≤ ∑ j, (if g j a = true then 1 else 0) :=
      Finset.single_le_sum (f := fun j => if g j a = true then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [hi, if_true] at h2
    omega

end ExGrid_lstep_aux

open ExGrid_lstep_aux in
theorem solution (r : ℕ) (hr : 2 ≤ r) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : ¬ IsMinor (grid r) G) (C S T : Finset V) (P : List (List V)) (hP : IsLinkage G C S T P)
    (hPne : P ≠ []) (L : ℕ) (S' T' : Fin L → Finset V) (Q : Fin L → List (List V))
    (hQ : ∀ l, IsLinkage G C (S' l) (T' l) (Q l)) (b : ℕ) (hb : ∀ l, b ≤ (Q l).length)
    (hbt : 2 * (Nrows r + 1) ≤ b) (ha : 2 * L * Dcols r ^ 2 * b ≤ P.length) :
    ∃ p ∈ P, ∀ l, ∃ L' : List (List V), IsLinkage G C (S' l) (T' l) L' ∧
      b ≤ cfac r * L'.length ∧ ∀ q ∈ L', ∀ v ∈ q, v ∉ p := by
  have hPG : ∀ p ∈ P, List.IsChain G.Adj p := fun p hp => (hP.1 p hp).1.2.2
  have hcr := fun l => crit_exists G C (S' l) (T' l) P hPG (Q l) (hQ l) b (hb l)
  choose Q' hQlen hQlk hQcrit using hcr
  let R : List V → List V → Bool := fun p q => decide (∀ v ∈ q, v ∉ p)
  by_cases hs : ∃ p ∈ P, ∀ l, b ≤ cfac r * (Q' l).countP (R p)
  · obtain ⟨p, hp, hpl⟩ := hs
    refine ⟨p, hp, fun l => ⟨(Q' l).filter (R p),
      linkage_sublist List.filter_sublist (hQlk l), ?_, ?_⟩⟩
    · rw [← List.countP_eq_length_filter]; exact hpl l
    · intro q hq v hv
      rw [List.mem_filter] at hq
      have := hq.2
      simp only [R, decide_eq_true_eq] at this
      exact this v hv
  · exfalso
    push Not at hs
    obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil P hPne
    obtain ⟨l0, _⟩ := hs p0 hp0
    have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) l0.isLt
    let bad : Fin L → List V → Bool := fun l p => decide (cfac r * (Q' l).countP (R p) < b)
    have hcount : P.length ≤ ∑ l, P.countP (bad l) := by
      apply length_le_sum_countP
      intro p hp
      obtain ⟨l, hl⟩ := hs p hp
      exact ⟨l, by simp [bad, hl]⟩
    obtain ⟨l, -, hl⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
      (f := fun _ => 2 * Dcols r ^ 2 * b) (g := fun l => P.countP (bad l))
      ⟨l0, Finset.mem_univ _⟩ (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        calc L * (2 * Dcols r ^ 2 * b) = 2 * L * Dcols r ^ 2 * b := by ring
          _ ≤ P.length := ha
          _ ≤ _ := hcount)
    obtain ⟨Hs, hHsub, hHlen, Vs, hVsub, hVlen, hVR⟩ :=
      lemma6 (P.filter (bad l)) (Q' l) R (Nrows r + 1) b (hQlen l) hbt (by
        intro a ha
        rw [List.mem_filter] at ha
        have := ha.2
        simp only [bad, decide_eq_true_eq] at this
        exact this)
    have hPl : (P.filter (bad l)).length = P.countP (bad l) := (List.countP_eq_length_filter).symm
    apply hG
    refine gridcase r hr G C S T (S' l) (T' l) P (Q' l) hP (hQlk l) ?_ Vs Hs
      (hVsub.trans List.filter_sublist) hHsub ?_ (by rw [hHlen]) ?_
    · have := hQcrit l
      rwa [hQlen l] at this ⊢
    · intro v hv q hq
      have := hVR v hv q hq
      simp only [R, decide_eq_false_iff_not, not_forall, not_not] at this
      obtain ⟨x, hxq, hxv⟩ := this
      exact ⟨x, hxv, hxq⟩
    · rw [hQlen l]
      have : 2 * Dcols r ^ 2 * b ≤ 2 * Vs.length := by
        have h1 : 2 * Dcols r ^ 2 * b ≤ P.countP (bad l) := hl
        omega
      nlinarith
