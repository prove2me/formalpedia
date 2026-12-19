-- Prove2me | solution 1 for FairCoreImputations.theorem_11_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:56:50.800669+00:00
-- url     : https://prove2.me/submissions/1e04f59d-cfc0-4665-8e76-82d1cf408fbc

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm
import Definitions.hex_42.hex_cf.Def_FairCoreImputations_Algorithm_v2
import Definitions.hex_71.hex_94.Def_FairCoreImputations_Leximax_v2
import Definitions.hex_10.hex_fd.Def_FairCoreImputations_MinSpread
import Definitions.hex_23.hex_0f.Def_FairCoreImputations_MinSpread_v2

section
open Finset AssignmentGame.CoreLP FairCoreImputations
namespace FCI9
variable {U V : Type*} [Fintype U] [Fintype V]
lemma adj_graphOf {T : Finset (U × V)} {x y : U ⊕ V} (h : (graphOf T).Adj x y) :
    ∃ e ∈ T, (x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨ (x = Sum.inr e.2 ∧ y = Sum.inl e.1) := by
  simp only [graphOf, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩
  · exact ⟨e, he, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨e, he, Or.inr ⟨h2, h1⟩⟩
lemma adj_of_mem {T : Finset (U × V)} {e : U × V} (he : e ∈ T) :
    (graphOf T).Adj (Sum.inl e.1) (Sum.inr e.2) := by
  simp only [graphOf, SimpleGraph.fromRel_adj]
  exact ⟨Sum.inl_ne_inr, Or.inl ⟨e, he, rfl, rfl⟩⟩
lemma reach_of_mem {T : Finset (U × V)} {e : U × V} (he : e ∈ T) :
    (graphOf T).Reachable (Sum.inl e.1) (Sum.inr e.2) := (adj_of_mem he).reachable
lemma closed_reach {T : Finset (U × V)} (S : Set (U ⊕ V))
    (hS : ∀ e ∈ T, (Sum.inl e.1 ∈ S ↔ Sum.inr e.2 ∈ S)) {x y : U ⊕ V}
    (h : (graphOf T).Reachable x y) : (x ∈ S ↔ y ∈ S) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih =>
    refine Iff.trans ?_ ih
    obtain ⟨e, he, h⟩ := adj_graphOf hadj
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hS e he
    · exact (hS e he).symm
lemma reach_mono {T T2 : Finset (U × V)} (hT : T ⊆ T2) {x y : U ⊕ V}
    (h : (graphOf T).Reachable x y) : (graphOf T2).Reachable x y := by
  refine h.mono ?_
  intro a b hab
  simp only [graphOf, SimpleGraph.fromRel_adj] at hab ⊢
  refine ⟨hab.1, ?_⟩
  rcases hab.2 with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩
  · exact Or.inl ⟨e, hT he, h1, h2⟩
  · exact Or.inr ⟨e, hT he, h1, h2⟩
lemma reach_restrict {T T2 : Finset (U × V)} (S : Set (U ⊕ V))
    (hS : ∀ e ∈ T, (Sum.inl e.1 ∈ S ↔ Sum.inr e.2 ∈ S))
    (hT : ∀ e ∈ T, Sum.inl e.1 ∈ S → e ∈ T2) {x y : U ⊕ V} (hx : x ∈ S)
    (h : (graphOf T).Reachable x y) : (graphOf T2).Reachable x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj q ih =>
    obtain ⟨e, he, h⟩ := adj_graphOf hadj
    have he2 : e ∈ T2 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hT e he hx
      · exact hT e he ((hS e he).2 hx)
    have hb : b ∈ S := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hS e he).1 hx
      · exact (hS e he).2 hx
    have hab : (graphOf T2).Reachable a b := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact reach_of_mem he2
      · exact (reach_of_mem he2).symm
    exact hab.trans (ih hb)
lemma reach_insert [DecidableEq (U × V)] {T : Finset (U × V)} {e : U × V} {z z' : U ⊕ V}
    (hz : (z = Sum.inl e.1 ∧ z' = Sum.inr e.2) ∨ (z = Sum.inr e.2 ∧ z' = Sum.inl e.1))
    {y : U ⊕ V} (h : (graphOf (insert e T)).Reachable z y) :
    (graphOf T).Reachable z y ∨ (graphOf T).Reachable z' y := by
  let S : Set (U ⊕ V) := {w | (graphOf T).Reachable z w ∨ (graphOf T).Reachable z' w}
  have hS : ∀ f ∈ insert e T, (Sum.inl f.1 ∈ S ↔ Sum.inr f.2 ∈ S) := by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => Or.inr (SimpleGraph.Reachable.refl _),
          fun _ => Or.inl (SimpleGraph.Reachable.refl _)⟩
      · exact ⟨fun _ => Or.inl (SimpleGraph.Reachable.refl _),
          fun _ => Or.inr (SimpleGraph.Reachable.refl _)⟩
    · have r := reach_of_mem hf
      constructor
      · rintro (h | h)
        · exact Or.inl (h.trans r)
        · exact Or.inr (h.trans r)
      · rintro (h | h)
        · exact Or.inl (h.trans r.symm)
        · exact Or.inr (h.trans r.symm)
  exact (closed_reach S hS h).1 (Or.inl (SimpleGraph.Reachable.refl _))
lemma minSubtree_req (a : U → V → ℝ) (T : Finset (U × V)) (R req : Set (U ⊕ V)) :
    req ⊆ minSubtree a T R req := by
  unfold minSubtree
  exact Set.subset_sInter (fun X hX => hX.1)
lemma minSubtree_cases (a : U → V → ℝ) (T : Finset (U × V)) (R req : Set (U ⊕ V)) :
    minSubtree a T R req = Set.univ ∨
      (minSubtree a T R req ⊆ R ∧ ∀ x ∈ minSubtree a T R req, h0Component a x ⊆ minSubtree a T R req) := by
  unfold minSubtree
  by_cases hne : {X | req ⊆ X ∧ X ⊆ R ∧ (∀ x ∈ X, h0Component a x ⊆ X) ∧
      ((graphOf T).induce X).Connected} = ∅
  · left; rw [hne, Set.sInter_empty]
  · right
    obtain ⟨X0, hX0⟩ := Set.nonempty_iff_ne_empty.2 hne
    refine ⟨(Set.sInter_subset_of_mem hX0).trans hX0.2.1, ?_⟩
    intro x hx
    apply Set.subset_sInter
    intro X hX
    exact hX.2.2.1 x (hx X hX)
end FCI9
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations
namespace FCI9
variable {U V : Type*} [Fintype U] [Fintype V]
lemma setStatus_in {s : AlgState U V} {X : Set (U ⊕ V)} {st : Status} {y : U ⊕ V} (h : y ∈ X) :
    (setStatus s X st).status y = st := by
  simp [setStatus, h]
lemma setStatus_out {s : AlgState U V} {X : Set (U ⊕ V)} {st : Status} {y : U ⊕ V} (h : y ∉ X) :
    (setStatus s X st).status y = s.status y := by
  simp [setStatus, h]
@[simp] lemma setStatus_T (s : AlgState U V) (X : Set (U ⊕ V)) (st : Status) :
    (setStatus s X st).T = s.T := rfl
@[simp] lemma setStatus_root (s : AlgState U V) (X : Set (U ⊕ V)) (st : Status) :
    (setStatus s X st).root = s.root := rfl
@[simp] lemma setStatus_pay (s : AlgState U V) (X : Set (U ⊕ V)) (st : Status) :
    (setStatus s X st).pay = s.pay := rfl
@[simp] lemma setStatus_clock (s : AlgState U V) (X : Set (U ⊕ V)) (st : Status) :
    (setStatus s X st).clock = s.clock := rfl
@[simp] lemma cleanup_status (a : U → V → ℝ) (s : AlgState U V) :
    (cleanup a s).status = s.status := rfl
@[simp] lemma cleanup_pay (a : U → V → ℝ) (s : AlgState U V) : (cleanup a s).pay = s.pay := rfl
@[simp] lemma cleanup_clock (a : U → V → ℝ) (s : AlgState U V) :
    (cleanup a s).clock = s.clock := rfl
lemma mem_cleanup_T (a : U → V → ℝ) (s : AlgState U V) (e : U × V) :
    e ∈ (cleanup a s).T ↔ e ∈ s.T ∧ (e ∈ tightCore a ∨
      (s.status (Sum.inl e.1) ≠ .bin ∧ s.status (Sum.inr e.2) ≠ .bin)) := by
  simp [cleanup]
lemma mem_cleanup_root (a : U → V → ℝ) (s : AlgState U V) (x : U ⊕ V) :
    x ∈ (cleanup a s).root ↔ x ∈ s.root ∧ s.status x = .active := by
  simp [cleanup]
def EdgesHomog (s : AlgState U V) : Prop :=
  ∀ e ∈ s.T, s.status (Sum.inl e.1) = s.status (Sum.inr e.2)
def Inv (a : U → V → ℝ) (s : AlgState U V) : Prop :=
  EdgesHomog s ∧ tightCore a ⊆ s.T ∧
    ∀ x, s.status x = .active → ∃ r ∈ s.root, (graphOf s.T).Reachable x r
lemma homog_reach {s : AlgState U V} (h : EdgesHomog s) {x y : U ⊕ V}
    (hr : (graphOf s.T).Reachable x y) : s.status x = s.status y := by
  have := closed_reach {w | s.status w = s.status x} (fun e he => by
    simp only [Set.mem_setOf_eq]; rw [h e he]) hr
  exact (this.1 rfl).symm
lemma comp_closed (T : Finset (U × V)) (x : U ⊕ V) :
    ∀ e ∈ T, (Sum.inl e.1 ∈ compOf T x ↔ Sum.inr e.2 ∈ compOf T x) := by
  intro e he
  have r := reach_of_mem he
  simp only [compOf, Set.mem_setOf_eq]
  exact ⟨fun h => h.trans r, fun h => h.trans r.symm⟩
lemma mem_comp_self (T : Finset (U × V)) (x : U ⊕ V) : x ∈ compOf T x :=
  SimpleGraph.Reachable.refl _
lemma h0_closed_tight (a : U → V → ℝ) (X : Set (U ⊕ V))
    (hX : ∀ x ∈ X, h0Component a x ⊆ X) : ∀ e ∈ tightCore a, (Sum.inl e.1 ∈ X ↔ Sum.inr e.2 ∈ X) := by
  intro e he
  have r := reach_of_mem he
  constructor
  · intro h; exact hX _ h r
  · intro h; exact hX _ h r.symm
lemma inv_initial {d : Dir} {a : U → V → ℝ} {s : AlgState U V} (h : IsInitial d a s) : Inv a s := by
  obtain ⟨-, -, hT, -, hst⟩ := h
  have key : ∀ x, s.status x = .bin ∨ s.status x = .frozen := by
    intro x
    by_cases hf : IsFundamentalComponent a (h0Component a x)
    · exact Or.inl ((hst x).1 hf)
    · exact Or.inr ((hst x).2 hf)
  refine ⟨?_, hT ▸ subset_refl _, ?_⟩
  · intro e he
    rw [hT] at he
    have r := reach_of_mem he
    have heq : h0Component a (Sum.inl e.1) = h0Component a (Sum.inr e.2) := by
      ext y
      simp only [h0Component, compOf, Set.mem_setOf_eq]
      exact ⟨fun h => r.symm.trans h, fun h => r.trans h⟩
    by_cases hf : IsFundamentalComponent a (h0Component a (Sum.inl e.1))
    · rw [(hst _).1 hf, (hst _).1 (heq ▸ hf)]
    · rw [(hst _).2 hf, (hst _).2 (heq ▸ hf)]
  · intro x hx
    rcases key x with h | h <;> rw [h] at hx <;> cases hx
lemma activate_status_in {s : AlgState U V} {x y : U ⊕ V} (hy : y ∈ s.comp x) :
    (activateComp s x).status y = .active := setStatus_in hy
lemma activate_status_out {s : AlgState U V} {x y : U ⊕ V} (hy : y ∉ s.comp x) :
    (activateComp s x).status y = s.status y := setStatus_out hy
@[simp] lemma activate_T (s : AlgState U V) (x : U ⊕ V) : (activateComp s x).T = s.T := rfl
@[simp] lemma activate_root (s : AlgState U V) (x : U ⊕ V) :
    (activateComp s x).root = s.root ∪ s.comp x := rfl
lemma inv_activate {a : U → V → ℝ} {s : AlgState U V} (hI : Inv a s) (x : U ⊕ V) :
    Inv a (activateComp s x) := by
  obtain ⟨hH, hT, hR⟩ := hI
  refine ⟨?_, hT, ?_⟩
  · intro e he
    simp only [activate_T] at he
    have hc := comp_closed s.T x e he
    by_cases h1 : Sum.inl e.1 ∈ s.comp x
    · rw [activate_status_in h1, activate_status_in (hc.1 h1)]
    · have h2 : Sum.inr e.2 ∉ s.comp x := fun h => h1 (hc.2 h)
      rw [activate_status_out h1, activate_status_out h2]; exact hH e he
  · intro y hy
    simp only [activate_T, activate_root]
    by_cases h1 : y ∈ s.comp x
    · exact ⟨x, Or.inr (mem_comp_self _ _), (h1 : (graphOf s.T).Reachable x y).symm⟩
    · rw [activate_status_out h1] at hy
      obtain ⟨r, hr, hreach⟩ := hR y hy
      exact ⟨r, Or.inl hr, hreach⟩
lemma inv_settle {a : U → V → ℝ} {s : AlgState U V} (hI : Inv a s) (s1 : AlgState U V)
    (h1s : s1.status = s.status) (h1r : s1.root = s.root) (hT1 : s.T ⊆ s1.T)
    (D X : Set (U ⊕ V)) (st : Status) (hst : st ≠ .bin) (hst2 : st ≠ .active)
    (hD : ∀ e ∈ s1.T, (Sum.inl e.1 ∈ D ↔ Sum.inr e.2 ∈ D))
    (hnew : ∀ e ∈ s1.T, e ∉ s.T → Sum.inl e.1 ∈ D)
    (hX : X = Set.univ ∨ (X ⊆ D ∧ ∀ x ∈ X, h0Component a x ⊆ X)) :
    Inv a (cleanup a (setStatus (setStatus s1 (D \ X) .bin) X st)) := by
  classical
  obtain ⟨hH, hT, hR⟩ := hI
  set s2 := setStatus (setStatus s1 (D \ X) .bin) X st with hs2
  have st2 : ∀ y, s2.status y = if y ∈ X then st else if y ∈ D then .bin else s.status y := by
    intro y
    by_cases hyX : y ∈ X
    · rw [if_pos hyX, hs2, setStatus_in hyX]
    · rw [if_neg hyX, hs2, setStatus_out hyX]
      by_cases hyD : y ∈ D
      · rw [if_pos hyD, setStatus_in (show y ∈ D \ X from ⟨hyD, hyX⟩)]
      · rw [if_neg hyD, setStatus_out (show y ∉ D \ X from fun h => hyD h.1), h1s]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [mem_cleanup_T] at he
    obtain ⟨he1, he2⟩ := he
    simp only [cleanup_status]
    rw [st2, st2]
    rcases hX with hX | ⟨hXD, hXc⟩
    · simp [hX]
    by_cases hin : Sum.inl e.1 ∈ D
    · have hin2 := (hD e he1).1 hin
      by_cases hx1 : Sum.inl e.1 ∈ X <;> by_cases hx2 : Sum.inr e.2 ∈ X
      · simp [hx1, hx2]
      · exfalso
        rcases he2 with ht | ⟨-, hb⟩
        · exact hx2 ((h0_closed_tight a X hXc e ht).1 hx1)
        · rw [st2] at hb; simp [hx2, hin2] at hb
      · exfalso
        rcases he2 with ht | ⟨hb, -⟩
        · exact hx1 ((h0_closed_tight a X hXc e ht).2 hx2)
        · rw [st2] at hb; simp [hx1, hin] at hb
      · simp [hx1, hx2, hin, hin2]
    · have hin2 : Sum.inr e.2 ∉ D := fun h => hin ((hD e he1).2 h)
      have hx1 : Sum.inl e.1 ∉ X := fun h => hin (hXD h)
      have hx2 : Sum.inr e.2 ∉ X := fun h => hin2 (hXD h)
      have heT : e ∈ s.T := by
        by_contra hn; exact hin (hnew e he1 hn)
      simp only [hx1, hx2, hin, hin2, if_false]
      exact hH e heT
  · intro e he
    rw [mem_cleanup_T]
    exact ⟨hT1 (hT he), Or.inl he⟩
  · intro y hy
    simp only [cleanup_status] at hy
    rw [st2] at hy
    have hyX : y ∉ X := by intro h; rw [if_pos h] at hy; exact hst2 hy
    rw [if_neg hyX] at hy
    have hyD : y ∉ D := by intro h; rw [if_pos h] at hy; cases hy
    rw [if_neg hyD] at hy
    obtain ⟨r, hr, hreach⟩ := hR y hy
    let S : Set (U ⊕ V) := {w | (graphOf s.T).Reachable y w}
    have hSD : ∀ w ∈ S, w ∉ D := by
      intro w hw hwD
      have := closed_reach D hD (reach_mono hT1 (hw : (graphOf s.T).Reachable y w))
      exact hyD (this.2 hwD)
    have hSX : ∀ w ∈ S, w ∉ X := by
      intro w hw hwX
      rcases hX with hX | ⟨hXD, -⟩
      · rw [hX] at hyX; exact hyX trivial
      · exact hSD w hw (hXD hwX)
    have hSact : ∀ w ∈ S, s.status w = .active := by
      intro w hw; rw [← homog_reach hH hw, hy]
    have hS2 : ∀ w ∈ S, s2.status w = .active := by
      intro w hw; rw [st2, if_neg (hSX w hw), if_neg (hSD w hw), hSact w hw]
    refine ⟨r, ?_, ?_⟩
    · rw [mem_cleanup_root]
      exact ⟨by rw [setStatus_root, setStatus_root, h1r]; exact hr, hS2 r hreach⟩
    · apply reach_restrict S (comp_closed s.T y) _ (SimpleGraph.Reachable.refl _) hreach
      intro e he hS
      have hS' := (comp_closed s.T y e he).1 hS
      rw [mem_cleanup_T]
      refine ⟨hT1 he, Or.inr ⟨?_, ?_⟩⟩
      · rw [hS2 _ hS]; decide
      · rw [hS2 _ hS']; decide
lemma inv_merge {a : U → V → ℝ} {s : AlgState U V} (hI : Inv a s) (s1 : AlgState U V)
    (h1s : s1.status = s.status) (h1r : s1.root = s.root) (hT1 : s.T ⊆ s1.T) (z : U ⊕ V)
    (hz : s.status z = .active)
    (hnew : ∀ e ∈ s1.T, e ∉ s.T → Sum.inl e.1 ∈ compOf s1.T z) :
    Inv a (cleanup a (setStatus s1 (compOf s1.T z) .active)) := by
  classical
  obtain ⟨hH, hT, hR⟩ := hI
  set R := compOf s1.T z with hRdef
  set s2 := setStatus s1 R .active with hs2
  have hD := comp_closed s1.T z
  have st2 : ∀ y, s2.status y = if y ∈ R then .active else s.status y := by
    intro y
    by_cases hy : y ∈ R
    · rw [if_pos hy, hs2, setStatus_in hy]
    · rw [if_neg hy, hs2, setStatus_out hy, h1s]
  have outside : ∀ y, y ∉ R → s.status y = .active →
      ∃ r ∈ (cleanup a s2).root, (graphOf (cleanup a s2).T).Reachable y r := by
    intro y hyR hy
    obtain ⟨r, hr, hreach⟩ := hR y hy
    let S : Set (U ⊕ V) := {w | (graphOf s.T).Reachable y w}
    have hSR : ∀ w ∈ S, w ∉ R := by
      intro w hw hwR
      have := closed_reach R hD (reach_mono hT1 (hw : (graphOf s.T).Reachable y w))
      exact hyR (this.2 hwR)
    have hS2 : ∀ w ∈ S, s2.status w = .active := by
      intro w hw; rw [st2, if_neg (hSR w hw), ← homog_reach hH hw, hy]
    refine ⟨r, ?_, ?_⟩
    · rw [mem_cleanup_root]
      exact ⟨by rw [setStatus_root, h1r]; exact hr, hS2 r hreach⟩
    · apply reach_restrict S (comp_closed s.T y) _ (SimpleGraph.Reachable.refl _) hreach
      intro e he hS
      have hS' := (comp_closed s.T y e he).1 hS
      rw [mem_cleanup_T]
      refine ⟨hT1 he, Or.inr ⟨?_, ?_⟩⟩
      · rw [hS2 _ hS]; decide
      · rw [hS2 _ hS']; decide
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [mem_cleanup_T] at he
    obtain ⟨he1, -⟩ := he
    simp only [cleanup_status]
    rw [st2, st2]
    by_cases hin : Sum.inl e.1 ∈ R
    · rw [if_pos hin, if_pos ((hD e he1).1 hin)]
    · have hin2 : Sum.inr e.2 ∉ R := fun h => hin ((hD e he1).2 h)
      rw [if_neg hin, if_neg hin2]
      have heT : e ∈ s.T := by by_contra hn; exact hin (hnew e he1 hn)
      exact hH e heT
  · intro e he
    rw [mem_cleanup_T]
    exact ⟨hT1 (hT he), Or.inl he⟩
  · intro y hy
    simp only [cleanup_status] at hy
    rw [st2] at hy
    by_cases hyR : y ∈ R
    · obtain ⟨r, hr, hreach⟩ := hR z hz
      have hrR : r ∈ R := (closed_reach R hD (reach_mono hT1 hreach)).1 (mem_comp_self _ _)
      refine ⟨r, ?_, ?_⟩
      · rw [mem_cleanup_root]
        refine ⟨by rw [setStatus_root, h1r]; exact hr, ?_⟩
        rw [st2, if_pos hrR]
      · have h1 : (graphOf s1.T).Reachable y r :=
          (hyR : (graphOf s1.T).Reachable z y).symm.trans (reach_mono hT1 hreach)
        apply reach_restrict R hD _ hyR h1
        intro e he hS
        have hS' := (hD e he).1 hS
        rw [mem_cleanup_T]
        refine ⟨he, Or.inr ⟨?_, ?_⟩⟩
        · rw [st2, if_pos hS]; decide
        · rw [st2, if_pos hS']; decide
    · rw [if_neg hyR] at hy
      exact outside y hyR hy
lemma endpoint_in_comp [DecidableEq (U × V)] {T : Finset (U × V)} {e : U × V} {z z' : U ⊕ V}
    (hor : (z = Sum.inl e.1 ∧ z' = Sum.inr e.2) ∨ (z = Sum.inr e.2 ∧ z' = Sum.inl e.1)) :
    ∀ f ∈ insert e T, f ∉ T → Sum.inl f.1 ∈ compOf (insert e T) z := by
  intro f hf hfT
  have : f = e := by
    rcases Finset.mem_insert.1 hf with h | h
    · exact h
    · exact absurd h hfT
  subst this
  rcases hor with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact mem_comp_self _ _
  · exact (reach_of_mem (Finset.mem_insert_self f T)).symm
lemma inv_step {d : Dir} {a : U → V → ℝ} {stop : AlgState U V → Prop} {s s' : AlgState U V}
    (hI : Inv a s) (h : Step d a stop s s') : Inv a s' := by
  cases h with
  | activate x _ _ => exact inv_activate hI x
  | repaired x _ _ =>
    unfold finishRepaired
    exact inv_settle hI s rfl rfl (subset_refl _) (s.comp x) _ .fullyRepaired (by decide) (by decide)
      (comp_closed s.T x) (fun e he hn => absurd he hn) (minSubtree_cases a _ _ _)
  | legitimate e z z' hl =>
    obtain ⟨hor, -, -, -, -, hz, -, -, -⟩ := hl
    classical
    unfold processEdge
    dsimp only
    rcases hst : s.status z' with _ | _ | _ | _ <;> (try rw [hst]) <;> dsimp only
    · apply inv_merge hI
      · rfl
      · rfl
      · exact Finset.subset_insert _ _
      · exact hz
      · exact endpoint_in_comp hor
    all_goals
      apply inv_settle hI
      · rfl
      · rfl
      · exact Finset.subset_insert _ _
      · decide
      · decide
      · exact comp_closed _ z
      · exact endpoint_in_comp hor
      · exact minSubtree_cases a _ _ _
  | advance δ _ _ _ _ _ _ => exact hI
end FCI9
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations
namespace FCI9
variable {U V : Type*} [Fintype U] [Fintype V]
def Settled (s : AlgState U V) (x : U ⊕ V) : Prop :=
  s.status x = .frozen ∨ s.status x = .fullyRepaired
noncomputable def numSettled (s : AlgState U V) : ℕ :=
  open Classical in (univ.filter (fun x => Settled s x)).card
noncomputable def numBin (s : AlgState U V) : ℕ :=
  open Classical in (univ.filter (fun x => s.status x = .bin)).card
lemma numSettled_le (s : AlgState U V) : numSettled s ≤ Fintype.card (U ⊕ V) := by
  classical
  unfold numSettled
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
lemma numBin_le (s : AlgState U V) : numBin s ≤ Fintype.card (U ⊕ V) := by
  classical
  unfold numBin
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
lemma numSettled_lt {s s' : AlgState U V} (hmono : ∀ x, Settled s x → Settled s' x)
    (hnew : ∃ w, ¬ Settled s w ∧ Settled s' w) : numSettled s < numSettled s' := by
  classical
  unfold numSettled
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨w, h1, h2⟩ := hnew
    exact ⟨w, by simpa using h2, by simpa using h1⟩
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hmono x hx
lemma numSettled_eq {s s' : AlgState U V} (h : ∀ x, Settled s' x ↔ Settled s x) :
    numSettled s' = numSettled s := by
  classical
  unfold numSettled
  congr 1; ext x; simp [h x]
lemma numBin_lt {s s' : AlgState U V} (hmono : ∀ x, s'.status x = .bin → s.status x = .bin)
    (hnew : ∃ w, s.status w = .bin ∧ s'.status w ≠ .bin) : numBin s' < numBin s := by
  classical
  unfold numBin
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨w, h1, h2⟩ := hnew
    exact ⟨w, by simpa using h1, by simpa using h2⟩
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hmono x hx
noncomputable def Phi (s : AlgState U V) : ℕ :=
  (Fintype.card (U ⊕ V) + 1) * (Fintype.card (U ⊕ V) - numSettled s) + numBin s
lemma Phi_lt_of_settle {s s' : AlgState U V} (h : numSettled s < numSettled s') : Phi s' < Phi s := by
  unfold Phi
  have h1 := numSettled_le s'
  have h2 := numBin_le s'
  set N := Fintype.card (U ⊕ V)
  obtain ⟨k, hk⟩ : ∃ k, N - numSettled s = (N - numSettled s') + 1 + k := ⟨numSettled s' - numSettled s - 1, by omega⟩
  rw [hk]
  nlinarith
lemma Phi_lt_of_bin {s s' : AlgState U V} (h1 : numSettled s' = numSettled s)
    (h2 : numBin s' < numBin s) : Phi s' < Phi s := by
  unfold Phi; rw [h1]; omega
lemma settle_numSettled {a : U → V → ℝ} {s : AlgState U V} (s1 : AlgState U V)
    (h1s : s1.status = s.status) (D X : Set (U ⊕ V)) (st : Status)
    (hst : st = .frozen ∨ st = .fullyRepaired)
    (hDX : ∀ y ∈ D, y ∉ X → ¬ Settled s y) (hw : ∃ w ∈ X, ¬ Settled s w) :
    numSettled s < numSettled (cleanup a (setStatus (setStatus s1 (D \ X) .bin) X st)) := by
  classical
  have st2 : ∀ y, (cleanup a (setStatus (setStatus s1 (D \ X) .bin) X st)).status y =
      if y ∈ X then st else if y ∈ D then .bin else s.status y := by
    intro y
    simp only [cleanup_status]
    by_cases hyX : y ∈ X
    · rw [if_pos hyX, setStatus_in hyX]
    · rw [if_neg hyX, setStatus_out hyX]
      by_cases hyD : y ∈ D
      · rw [if_pos hyD, setStatus_in (show y ∈ D \ X from ⟨hyD, hyX⟩)]
      · rw [if_neg hyD, setStatus_out (show y ∉ D \ X from fun h => hyD h.1), h1s]
  apply numSettled_lt
  · intro x hx
    unfold Settled; rw [st2]
    by_cases hxX : x ∈ X
    · rw [if_pos hxX]; exact hst
    · rw [if_neg hxX]
      by_cases hxD : x ∈ D
      · exact absurd hx (hDX x hxD hxX)
      · rw [if_neg hxD]; exact hx
  · obtain ⟨w, hwX, hw⟩ := hw
    refine ⟨w, hw, ?_⟩
    unfold Settled; rw [st2, if_pos hwX]; exact hst
lemma settled_of_status {s : AlgState U V} {x : U ⊕ V} (h : s.status x = .active ∨ s.status x = .bin) :
    ¬ Settled s x := by
  unfold Settled
  rcases h with h | h <;> rw [h] <;> decide
lemma comp_status {a : U → V → ℝ} {s : AlgState U V} (hI : Inv a s) {x y : U ⊕ V}
    (hy : y ∈ s.comp x) : s.status y = s.status x :=
  (homog_reach hI.1 hy).symm
lemma step_measure {d : Dir} {a : U → V → ℝ} {stop : AlgState U V → Prop} {s s' : AlgState U V}
    (hI : Inv a s) (h : Step d a stop s s') :
    (s'.status = s.status ∧ ¬ AnyEvent d a s ∧ (AnyEvent d a s' ∨ stop s')) ∨ Phi s' < Phi s := by
  classical
  cases h with
  | activate x hx _ =>
    right
    apply Phi_lt_of_bin
    · apply numSettled_eq
      intro y
      by_cases hy : y ∈ s.comp x
      · rw [Settled, Settled, activate_status_in hy, comp_status hI hy, hx]
        simp
      · rw [Settled, Settled, activate_status_out hy]
    · apply numBin_lt
      · intro y hy
        by_cases hyc : y ∈ s.comp x
        · rw [activate_status_in hyc] at hy; cases hy
        · rwa [activate_status_out hyc] at hy
      · exact ⟨x, hx, by rw [activate_status_in (mem_comp_self _ _)]; decide⟩
  | repaired x hx _ =>
    right
    apply Phi_lt_of_settle
    unfold finishRepaired
    apply settle_numSettled s rfl _ _ _ (Or.inr rfl)
    · intro y hy _
      exact settled_of_status (Or.inl (by rw [comp_status hI hy, hx]))
    · obtain ⟨r, hr, hreach⟩ := hI.2.2 x hx
      refine ⟨r, ?_, settled_of_status (Or.inl ?_)⟩
      · unfold minSub1
        apply minSubtree_req
        exact Or.inl ⟨hreach, hr⟩
      · rw [comp_status hI (show r ∈ s.comp x from hreach), hx]
  | legitimate e z z' hl =>
    right
    obtain ⟨hor, -, -, -, -, hz, -, -, -⟩ := hl
    have hz'R : ∀ T : Finset (U × V), z' ∈ compOf (insert e T) z := by
      intro T
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact reach_of_mem (Finset.mem_insert_self e T)
      · exact (reach_of_mem (Finset.mem_insert_self e T)).symm
    have hR : ∀ y, y ∈ compOf (insert e s.T) z → s.status y = s.status z ∨ s.status y = s.status z' := by
      intro y hy
      rcases reach_insert hor hy with h | h
      · exact Or.inl (comp_status hI h)
      · exact Or.inr (comp_status hI h)
    unfold processEdge
    dsimp only
    rcases hst : s.status z' with _ | _ | _ | _ <;> (try rw [hst]) <;> dsimp only
    ·
      apply Phi_lt_of_bin
      · apply numSettled_eq
        intro y
        by_cases hy : y ∈ compOf (insert e s.T) z
        · rw [Settled, Settled, cleanup_status, setStatus_in hy]
          have : ¬ Settled s y := by
            apply settled_of_status
            rcases hR y hy with h | h
            · exact Or.inl (h.trans hz)
            · exact Or.inr (h.trans hst)
          unfold Settled at this
          simp only [this, iff_false]
          decide
        · rw [Settled, Settled, cleanup_status, setStatus_out hy]
      · apply numBin_lt
        · intro y hy
          rw [cleanup_status] at hy
          by_cases hyc : y ∈ compOf (insert e s.T) z
          · rw [setStatus_in hyc] at hy; cases hy
          · rwa [setStatus_out hyc] at hy
        · exact ⟨z', hst, by rw [cleanup_status, setStatus_in (hz'R s.T)]; decide⟩
    all_goals
      apply Phi_lt_of_settle
      refine settle_numSettled (a := a) _ ?_ _ _ _ ?_ ?_ ?_
      · rfl
      · first | exact Or.inl rfl | exact Or.inr rfl
      · intro y hy hyX
        rcases hR y hy with h | h
        · exact settled_of_status (Or.inl (h.trans hz))
        · first
          | exact settled_of_status (Or.inl (h.trans hst))
          | (exfalso; apply hyX; apply minSubtree_req
             rcases reach_insert hor hy with h' | h'
             · exfalso
               have := comp_status hI h'
               rw [this, hz] at h; rw [hst] at h; cases h
             · simp only [Set.mem_union]; left; left; exact h')
      · refine ⟨z, ?_, settled_of_status (Or.inl hz)⟩
        apply minSubtree_req
        simp only [Set.mem_union]
        first
        | (left; left; right; exact SimpleGraph.Reachable.refl _)
        | (right; exact SimpleGraph.Reachable.refl _)
  | advance δ _ hno _ _ _ hend =>
    left
    exact ⟨rfl, hno, hend⟩
noncomputable def Psi (d : Dir) (a : U → V → ℝ) (s : AlgState U V) : ℕ :=
  open Classical in 2 * Phi s + (if AnyEvent d a s then 0 else 1)
lemma Phi_congr {s s' : AlgState U V} (h : s'.status = s.status) : Phi s' = Phi s := by
  unfold Phi numSettled numBin Settled; rw [h]
lemma Psi_lt {d : Dir} {a : U → V → ℝ} {s s' : AlgState U V} (hI : Inv a s)
    (h : Step d a (fun _ => False) s s') : Psi d a s' < Psi d a s := by
  classical
  rcases step_measure hI h with ⟨hst, hno, hend⟩ | hlt
  · have hev : AnyEvent d a s' := by simpa using hend
    unfold Psi
    rw [Phi_congr hst, if_pos hev, if_neg hno]
    omega
  · unfold Psi
    split_ifs <;> omega
lemma Psi_le (d : Dir) (a : U → V → ℝ) (s : AlgState U V) :
    Psi d a s ≤ 2 * ((Fintype.card (U ⊕ V) + 1) * Fintype.card (U ⊕ V) + Fintype.card (U ⊕ V)) + 1 := by
  classical
  unfold Psi Phi
  have h1 := numBin_le s
  have h2 : Fintype.card (U ⊕ V) - numSettled s ≤ Fintype.card (U ⊕ V) := Nat.sub_le _ _
  have h3 := Nat.mul_le_mul_left (Fintype.card (U ⊕ V) + 1) h2
  split_ifs <;> omega
lemma run_length {d : Dir} {a : U → V → ℝ} (f : ℕ → AlgState U V) (k : ℕ)
    (h0 : IsInitial d a (f 0)) (hstep : ∀ t < k, Step d a (fun _ => False) (f t) (f (t + 1))) :
    k ≤ Psi d a (f 0) := by
  have key : ∀ t ≤ k, Inv a (f t) ∧ Psi d a (f t) + t ≤ Psi d a (f 0) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨inv_initial h0, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨hI, hP⟩ := ih (by omega)
      have hs := hstep t (by omega)
      exact ⟨inv_step hI hs, by have := Psi_lt hI hs; omega⟩
  have := (key k le_rfl).2
  omega
lemma numEdges_pos {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V}
    (h0 : IsInitial d a s) : 1 ≤ numEdges a := by
  classical
  obtain ⟨-, ⟨⟨x, -, hx, -⟩, -⟩, -⟩ := h0
  by_contra hm
  have hE : edges a = ∅ := by
    unfold numEdges at hm
    exact Finset.card_eq_zero.1 (by omega)
  have hzero : ∀ i j, a i j = 0 := by
    intro i j
    have : (i, j) ∉ edges a := by rw [hE]; simp
    simp [edges] at this
    exact le_antisymm this (ha i j)
  have hw : worth a univ univ = 0 := by
    unfold worth
    have : (matchings (univ : Finset U) (univ : Finset V)).sup' ⟨∅, empty_mem_matchings _ _⟩
        (fun P => ∑ p ∈ P, a p.1 p.2) =
        (matchings (univ : Finset U) (univ : Finset V)).sup' ⟨∅, empty_mem_matchings _ _⟩
        (fun _ => (0 : ℝ)) := by
      apply Finset.sup'_congr _ rfl
      intro P _; simp [hzero]
    rw [this]; exact Finset.sup'_const _ _
  have hmax : IsMaxWeightMatching a ∅ := by
    refine ⟨?_, Finset.empty_subset _, ?_⟩
    · simp [IsMatching]
    · rw [hw]; simp [weight]
  obtain ⟨e, he, -⟩ := hx ∅ hmax
  simp at he
lemma numCovered_le (a : U → V → ℝ) : numCoveredVertices a ≤ 2 * numEdges a := by
  classical
  unfold numCoveredVertices numEdges
  calc (Finset.univ.filter (fun q : U ⊕ V => ∃ e ∈ edges a, q = Sum.inl e.1 ∨ q = Sum.inr e.2)).card
      ≤ ((edges a).image (fun e => (Sum.inl e.1 : U ⊕ V)) ∪
          (edges a).image (fun e => (Sum.inr e.2 : U ⊕ V))).card := by
        apply Finset.card_le_card
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨e, he, h | h⟩ := hq
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, h.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, he, h.symm⟩)
    _ ≤ ((edges a).image (fun e => (Sum.inl e.1 : U ⊕ V))).card +
          ((edges a).image (fun e => (Sum.inr e.2 : U ⊕ V))).card := Finset.card_union_le _ _
    _ ≤ (edges a).card + (edges a).card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (edges a).card := by ring
lemma cost_bound {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) (f : ℕ → AlgState U V) (k : ℕ)
    (h0 : IsInitial .up a (f 0)) (hstep : ∀ t < k, LeximinStep a (f t) (f (t + 1))) :
    runCost a k ≤ 18 * numEdges a * numVertices U V ^ 3 := by
  have hk := (run_length f k h0 hstep).trans (Psi_le .up a (f 0))
  have hm := numEdges_pos ha h0
  have hc := numCovered_le a
  have hN : Fintype.card (U ⊕ V) = numVertices U V := by
    unfold numVertices; exact Fintype.card_sum
  rw [hN] at hk
  set n := numVertices U V
  set m := numEdges a
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    rw [this] at hk
    have : m = 0 := by
      have h1 : Fintype.card U = 0 := by unfold n numVertices at this; omega
      unfold m numEdges
      apply Finset.card_eq_zero.2
      apply Finset.eq_empty_of_forall_notMem
      intro e
      exact (Fintype.card_eq_zero_iff.1 h1).elim e.1
    omega
  unfold runCost classificationCost
  have hk' : k ≤ 2 * n ^ 2 + 4 * n + 1 := by nlinarith
  have e1 : (2 * m + numCoveredVertices a) * n ^ 3 ≤ 4 * m * n ^ 3 := by
    have : 2 * m + numCoveredVertices a ≤ 4 * m := by omega
    calc (2 * m + numCoveredVertices a) * n ^ 3 ≤ (4 * m) * n ^ 3 := Nat.mul_le_mul_right _ this
      _ = 4 * m * n ^ 3 := by ring
  have e2 : k * (m + n) ≤ (2 * n ^ 2 + 4 * n + 1) * (m + n) := Nat.mul_le_mul_right _ hk'
  have hn3 : n ≤ n ^ 3 := by nlinarith [Nat.pow_le_pow_right hn (show 1 ≤ 3 by norm_num)]
  have e3 : (2 * n ^ 2 + 4 * n + 1) * (m + n) ≤ 14 * m * n ^ 3 := by
    have h1 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
    have h2 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    have h4 : n ^ 3 = n * n ^ 2 := by ring
    nlinarith [Nat.mul_le_mul_left m h1, Nat.mul_le_mul_left m h2, Nat.mul_le_mul_left m hn3,
      Nat.mul_le_mul_right (n ^ 3) hm]
  calc (2 * m + numCoveredVertices a) * n ^ 3 + k * (m + n) ≤ 4 * m * n ^ 3 + 14 * m * n ^ 3 :=
        add_le_add e1 (e2.trans e3)
    _ = 18 * m * n ^ 3 := by ring
end FCI9
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations Filter Topology
namespace FCI9
variable {U V : Type*} [Fintype U] [Fintype V]
def val (p : Payoff U V) (c : ℝ) : Option (U ⊕ V) → ℝ
  | none => c
  | some x => profit p x
def PatEq (a : U → V → ℝ) (p : Payoff U V) (c : ℝ) (p' : Payoff U V) (c' : ℝ) : Prop :=
  (∀ o1 o2, val p c o1 ≤ val p c o2 ↔ val p' c' o1 ≤ val p' c' o2) ∧
    ∀ e, IsFairlyPaid a p e ↔ IsFairlyPaid a p' e
section pattern
variable {a : U → V → ℝ} {p p' : Payoff U V} {c c' : ℝ}
lemma PatEq.prof_le (h : PatEq a p c p' c') (x y : U ⊕ V) :
    profit p' x ≤ profit p' y ↔ profit p x ≤ profit p y := (h.1 (some x) (some y)).symm
lemma PatEq.sgn_le (h : PatEq a p c p' c') (d : Dir) (x y : U ⊕ V) :
    d.sgn * profit p' x ≤ d.sgn * profit p' y ↔ d.sgn * profit p x ≤ d.sgn * profit p y := by
  cases d
  · simp only [Dir.sgn, one_mul]; exact h.prof_le _ _
  · simp only [Dir.sgn, neg_mul, one_mul, neg_le_neg_iff]; exact h.prof_le _ _
lemma PatEq.clock_eq (h : PatEq a p c p' c') (x : U ⊕ V) :
    profit p' x = c' ↔ profit p x = c := by
  rw [le_antisymm_iff, le_antisymm_iff]
  exact and_congr (h.1 (some x) none).symm (h.1 none (some x)).symm
lemma PatEq.sgn_clock_le (h : PatEq a p c p' c') (d : Dir) (y : U ⊕ V) :
    d.sgn * c' ≤ d.sgn * profit p' y ↔ d.sgn * c ≤ d.sgn * profit p y := by
  cases d
  · simp only [Dir.sgn, one_mul]; exact (h.1 none (some y)).symm
  · simp only [Dir.sgn, neg_mul, one_mul, neg_le_neg_iff]; exact (h.1 (some y) none).symm
lemma extremeOn_iff (d : Dir) (C : Set (U ⊕ V)) (σ : Side) :
    ExtremeOn d a p C σ ↔ ∃ x ∈ C, sideOf x = σ ∧ IsEssential a x ∧
      ∀ y ∈ C, IsEssential a y → d.sgn * profit p x ≤ d.sgn * profit p y := by
  constructor
  · rintro ⟨m, ⟨-, hall⟩, x, hxC, hxs, hxe, hxm⟩
    exact ⟨x, hxC, hxs, hxe, fun y hy hye => by rw [hxm]; exact hall y hy hye⟩
  · rintro ⟨x, hxC, hxs, hxe, hall⟩
    exact ⟨profit p x, ⟨⟨x, hxC, hxe, rfl⟩, hall⟩, x, hxC, hxs, hxe, rfl⟩
lemma PatEq.extremeOn (h : PatEq a p c p' c') (d : Dir) (C : Set (U ⊕ V)) (σ : Side) :
    ExtremeOn d a p' C σ ↔ ExtremeOn d a p C σ := by
  simp only [extremeOn_iff, h.sgn_le]
lemma PatEq.extremeClock (h : PatEq a p c p' c') (d : Dir) (C : Set (U ⊕ V)) :
    IsExtremeValue d a p' C c' ↔ IsExtremeValue d a p C c := by
  unfold IsExtremeValue; simp only [h.clock_eq, h.sgn_clock_le]
lemma PatEq.fair (h : PatEq a p c p' c') (e : U × V) :
    IsFairlyPaid a p' e ↔ IsFairlyPaid a p e := (h.2 e).symm
end pattern
lemma anyEvent_congr {d : Dir} {a : U → V → ℝ} {s s' : AlgState U V} (hT : s'.T = s.T)
    (hst : s'.status = s.status) (h : PatEq a s.pay s.clock s'.pay s'.clock) :
    AnyEvent d a s' ↔ AnyEvent d a s := by
  have hc : s'.comp = s.comp := by funext x; simp [AlgState.comp, hT]
  unfold AnyEvent BinReady SomeFullyRepaired IsLegitimate IsFullyRepaired ExtremeOnlyOn
  simp only [hc, hst, hT, h.extremeClock, h.extremeOn, h.fair]
noncomputable def rr (d : Dir) (a : U → V → ℝ) (s : AlgState U V) : Option (U ⊕ V) → ℝ
  | none => d.sgn
  | some x => rate d a s x
lemma val_adv (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (δ : ℝ) (o : Option (U ⊕ V)) :
    val (advanceBy d a s δ).pay (advanceBy d a s δ).clock o =
      val s.pay s.clock o + rr d a s o * δ := by
  rcases o with _ | (i | j) <;> rfl
lemma ev_affine (c1 r1 c2 r2 δ : ℝ) (h : r1 = r2 ∨ c1 + r1 * δ ≠ c2 + r2 * δ) :
    ∀ᶠ t in 𝓝 δ, (c1 + r1 * δ ≤ c2 + r2 * δ ↔ c1 + r1 * t ≤ c2 + r2 * t) ∧
      (c1 + r1 * δ = c2 + r2 * δ ↔ c1 + r1 * t = c2 + r2 * t) := by
  rcases h with h | h
  · subst h
    exact Filter.Eventually.of_forall fun t =>
      ⟨by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith⟩
  · have hc : Continuous fun t : ℝ => c1 + r1 * t := by fun_prop
    have hc2 : Continuous fun t : ℝ => c2 + r2 * t := by fun_prop
    rcases lt_or_gt_of_ne h with hl | hl
    · filter_upwards [hc.continuousAt.eventually_lt hc2.continuousAt hl] with t ht
      exact ⟨iff_of_true hl.le ht.le, iff_of_false h ht.ne⟩
    · filter_upwards [hc2.continuousAt.eventually_lt hc.continuousAt hl] with t ht
      exact ⟨iff_of_false (not_le.2 hl) (not_le.2 ht), iff_of_false h ht.ne'⟩
lemma breakpoint {d : Dir} {a : U → V → ℝ} {s : AlgState U V} {δ : ℝ} (hδ : 0 < δ)
    (hmid : ∀ δ' ∈ Set.Ioo 0 δ, ¬ AnyEvent d a (advanceBy d a s δ'))
    (hend : AnyEvent d a (advanceBy d a s δ)) :
    (∃ o1 o2, rr d a s o1 ≠ rr d a s o2 ∧
      val s.pay s.clock o1 + rr d a s o1 * δ = val s.pay s.clock o2 + rr d a s o2 * δ) ∨
    (∃ i j, rate d a s (Sum.inl i) + rate d a s (Sum.inr j) ≠ 0 ∧
      (s.pay.1 i + s.pay.2 j) + (rate d a s (Sum.inl i) + rate d a s (Sum.inr j)) * δ =
        a i j + 0 * δ) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have A : ∀ o1 o2, ∀ᶠ t in 𝓝 δ,
      (val (advanceBy d a s δ).pay (advanceBy d a s δ).clock o1 ≤
          val (advanceBy d a s δ).pay (advanceBy d a s δ).clock o2 ↔
        val (advanceBy d a s t).pay (advanceBy d a s t).clock o1 ≤
          val (advanceBy d a s t).pay (advanceBy d a s t).clock o2) := by
    intro o1 o2
    simp only [val_adv]
    have := ev_affine (val s.pay s.clock o1) (rr d a s o1) (val s.pay s.clock o2) (rr d a s o2) δ
      (by
        by_cases h : rr d a s o1 = rr d a s o2
        · exact Or.inl h
        · exact Or.inr (h1 _ _ h))
    exact this.mono fun t ht => ht.1
  have B : ∀ e : U × V, ∀ᶠ t in 𝓝 δ,
      (IsFairlyPaid a (advanceBy d a s δ).pay e ↔ IsFairlyPaid a (advanceBy d a s t).pay e) := by
    rintro ⟨i, j⟩
    have := ev_affine (s.pay.1 i + s.pay.2 j) (rate d a s (Sum.inl i) + rate d a s (Sum.inr j))
      (a i j) 0 δ
      (by
        by_cases h : rate d a s (Sum.inl i) + rate d a s (Sum.inr j) = 0
        · exact Or.inl h
        · exact Or.inr (h2 _ _ h))
    refine this.mono fun t ht => ?_
    have e1 : ∀ u, IsFairlyPaid a (advanceBy d a s u).pay (i, j) ↔
        (s.pay.1 i + s.pay.2 j) + (rate d a s (Sum.inl i) + rate d a s (Sum.inr j)) * u =
          a i j + 0 * u := by
      intro u
      unfold IsFairlyPaid advanceBy
      dsimp only
      constructor <;> intro h <;> linarith
    rw [e1, e1]; exact ht.2
  have hev : ∀ᶠ t in 𝓝 δ, PatEq a (advanceBy d a s δ).pay (advanceBy d a s δ).clock
      (advanceBy d a s t).pay (advanceBy d a s t).clock := by
    have hA := Filter.eventually_all.2 fun o1 => Filter.eventually_all.2 (A o1)
    have hB := Filter.eventually_all.2 B
    filter_upwards [hA, hB] with t ht1 ht2
    exact ⟨ht1, ht2⟩
  have hev' : ∀ᶠ t in 𝓝[<] δ, PatEq a (advanceBy d a s δ).pay (advanceBy d a s δ).clock
      (advanceBy d a s t).pay (advanceBy d a s t).clock ∧ t ∈ Set.Ioo 0 δ :=
    (hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hδ)
  obtain ⟨t, hP, ht⟩ := hev'.exists
  exact hmid t ht ((anyEvent_congr (s := advanceBy d a s δ) (s' := advanceBy d a s t)
    rfl rfl hP).2 hend)
end FCI9
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations Filter Topology
namespace FCI9
variable {U V : Type*} [Fintype U] [Fintype V]
def Grid (D : ℕ) (M : ℝ) (v : ℝ) : Prop := ∃ N : ℤ, v = N / D ∧ |v| ≤ M
lemma Grid.dbl {D : ℕ} {M v : ℝ} (h : Grid D M v) : Grid (D * 2) (4 * M) v := by
  obtain ⟨N, hv, hM⟩ := h
  refine ⟨2 * N, ?_, by linarith [abs_nonneg v]⟩
  rw [hv]; push_cast
  rw [mul_comm (D : ℝ) 2, mul_div_mul_left _ _ two_ne_zero]
lemma Grid.pow {D : ℕ} {M v : ℝ} (h : Grid D M v) (t : ℕ) : Grid (D * 2 ^ t) (M * 4 ^ t) v := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have := ih.dbl
    rw [show D * 2 ^ (t + 1) = D * 2 ^ t * 2 by ring, show M * 4 ^ (t + 1) = 4 * (M * 4 ^ t) by ring]
    exact this
lemma rate_int (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (x : U ⊕ V) :
    ∃ z : ℤ, rate d a s x = z ∧ |z| ≤ 1 := by
  unfold rate
  split_ifs
  · cases d
    · exact ⟨1, by simp [Dir.sgn]⟩
    · exact ⟨-1, by simp [Dir.sgn]⟩
  · cases d
    · exact ⟨-1, by simp [Dir.sgn]⟩
    · exact ⟨1, by simp [Dir.sgn]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
lemma rr_int (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (o : Option (U ⊕ V)) :
    ∃ z : ℤ, rr d a s o = z ∧ |z| ≤ 1 := by
  rcases o with _ | x
  · cases d
    · exact ⟨1, by simp [rr, Dir.sgn]⟩
    · exact ⟨-1, by simp [rr, Dir.sgn]⟩
  · exact rate_int d a s x
lemma delta_grid {D : ℕ} {M δ : ℝ} {K β : ℤ} (hD : (D : ℝ) ≠ 0) (hβ : β ≠ 0) (hβ2 : |β| ≤ 2)
    (h : (β : ℝ) * δ = K / D) (hK : |(K : ℝ) / D| ≤ M) : Grid (D * 2) M δ := by
  have hβD : (β : ℝ) * δ * D = K := by rw [h, div_mul_cancel₀ _ hD]
  have habs : |(β : ℝ)| * |δ| ≤ M := by rw [← abs_mul, h]; exact hK
  have h1 : (1 : ℝ) ≤ |(β : ℝ)| := by
    have := Int.one_le_abs hβ
    rw [← Int.cast_abs]; exact_mod_cast this
  have hbd : |δ| ≤ M := by nlinarith [abs_nonneg δ]
  have hcases : β = -2 ∨ β = -1 ∨ β = 1 ∨ β = 2 := by
    rw [abs_le] at hβ2; omega
  have hD2 : ((D * 2 : ℕ) : ℝ) ≠ 0 := by push_cast; exact mul_ne_zero hD two_ne_zero
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨-K, ?_, hbd⟩
    rw [eq_div_iff hD2]; push_cast at hβD ⊢; linear_combination -hβD
  · refine ⟨-2 * K, ?_, hbd⟩
    rw [eq_div_iff hD2]; push_cast at hβD ⊢; linear_combination -2 * hβD
  · refine ⟨2 * K, ?_, hbd⟩
    rw [eq_div_iff hD2]; push_cast at hβD ⊢; linear_combination 2 * hβD
  · refine ⟨K, ?_, hbd⟩
    rw [eq_div_iff hD2]; push_cast at hβD ⊢; linear_combination hβD
lemma grid_move {D : ℕ} {M v δ r : ℝ} (hD : (D : ℝ) ≠ 0) (hv : Grid D M v)
    (hδ : Grid (D * 2) (3 * M) δ) (hr : ∃ z : ℤ, r = z ∧ |z| ≤ 1) :
    Grid (D * 2) (4 * M) (v + r * δ) := by
  obtain ⟨N, hvN, hvM⟩ := hv
  obtain ⟨N', hδN, hδM⟩ := hδ
  obtain ⟨z, rfl, hz⟩ := hr
  have hz' : |(z : ℝ)| ≤ 1 := by rw [← Int.cast_abs]; exact_mod_cast hz
  refine ⟨2 * N + z * N', ?_, ?_⟩
  · rw [hvN, hδN]; push_cast
    field_simp
  · calc |v + z * δ| ≤ |v| + |(z : ℝ)| * |δ| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ M + 1 * (3 * M) := by
          gcongr
      _ = 4 * M := by ring
lemma step_grid {d : Dir} {a : U → V → ℝ} {s s' : AlgState U V}
    (hstep : Step d a (fun _ => False) s s') {D : ℕ} {M : ℝ} (hD : (D : ℝ) ≠ 0)
    (ha : ∀ i j, Grid D M (a i j)) (hs : ∀ o, Grid D M (val s.pay s.clock o)) :
    ∀ o, Grid (D * 2) (4 * M) (val s'.pay s'.clock o) := by
  cases hstep with
  | activate x hx hm => exact fun o => (hs o).dbl
  | repaired x hx hf => exact fun o => (hs o).dbl
  | legitimate e z z' h =>
    have hp : (processEdge a s e z z').pay = s.pay ∧ (processEdge a s e z z').clock = s.clock := by
      unfold processEdge; dsimp only; split <;> exact ⟨rfl, rfl⟩
    rw [hp.1, hp.2]; exact fun o => (hs o).dbl
  | advance δ hrun hno hstop hδ hmid hend =>
    have hend' : AnyEvent d a (advanceBy d a s δ) := hend.resolve_right id
    have hmid' : ∀ δ' ∈ Set.Ioo 0 δ, ¬ AnyEvent d a (advanceBy d a s δ') :=
      fun δ' h => (hmid δ' h).1
    have hM : 0 ≤ M := (abs_nonneg _).trans (hs none).choose_spec.2
    have hδg : Grid (D * 2) (3 * M) δ := by
      rcases breakpoint hδ hmid' hend' with ⟨o1, o2, hne, heq⟩ | ⟨i, j, hne, heq⟩
      · obtain ⟨z1, hz1, hz1b⟩ := rr_int d a s o1
        obtain ⟨z2, hz2, hz2b⟩ := rr_int d a s o2
        obtain ⟨N1, h1, hb1⟩ := hs o1
        obtain ⟨N2, h2, hb2⟩ := hs o2
        refine delta_grid (K := N2 - N1) (β := z1 - z2) hD ?_ ?_ ?_ ?_
        · intro h0; apply hne; rw [hz1, hz2]; congr 1; omega
        · rw [abs_le] at hz1b hz2b ⊢; constructor <;> omega
        · push_cast; rw [sub_div, ← h1, ← h2, ← hz1, ← hz2]; linarith
        · push_cast; rw [sub_div, ← h1, ← h2]
          calc |val s.pay s.clock o2 - val s.pay s.clock o1|
              ≤ |val s.pay s.clock o2| + |val s.pay s.clock o1| := abs_sub _ _
            _ ≤ 3 * M := by linarith
      · obtain ⟨z1, hz1, hz1b⟩ := rate_int d a s (Sum.inl i)
        obtain ⟨z2, hz2, hz2b⟩ := rate_int d a s (Sum.inr j)
        obtain ⟨N1, h1, hb1⟩ := hs (some (Sum.inl i))
        obtain ⟨N2, h2, hb2⟩ := hs (some (Sum.inr j))
        obtain ⟨N3, h3, hb3⟩ := ha i j
        simp only [val, profit, Sum.elim_inl, Sum.elim_inr] at h1 h2 hb1 hb2
        refine delta_grid (K := N3 - N1 - N2) (β := z1 + z2) hD ?_ ?_ ?_ ?_
        · intro h0; apply hne; rw [hz1, hz2]; push_cast; exact_mod_cast h0
        · rw [abs_le] at hz1b hz2b ⊢; constructor <;> omega
        · push_cast; rw [sub_div, sub_div, ← h1, ← h2, ← h3, ← hz1, ← hz2]; linarith
        · push_cast; rw [sub_div, sub_div, ← h1, ← h2, ← h3]
          calc |a i j - s.pay.1 i - s.pay.2 j| ≤ |a i j| + |s.pay.1 i| + |s.pay.2 j| := by
                have := abs_sub (a i j - s.pay.1 i) (s.pay.2 j)
                have := abs_sub (a i j) (s.pay.1 i)
                linarith
            _ ≤ 3 * M := by linarith
    intro o
    rw [val_adv]
    exact grid_move hD (hs o) hδg (rr_int d a s o)
end FCI9
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations Filter Topology
namespace FCI9
lemma input_grid (q : ℚ) (D : ℕ) (hD : 0 < D) (hdvd : q.den ∣ D) (L : ℕ) (hL : bitSize q ≤ L) :
    Grid D (2 ^ L) (q : ℝ) := by
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨q.num * c, ?_, ?_⟩
  · rw [hc, Rat.cast_def]; push_cast
    have : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
    field_simp
  · have hnum : |(q : ℝ)| ≤ q.num.natAbs := by
      rw [Rat.cast_def, abs_div]
      have h1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
      rw [abs_of_pos (by positivity : (0 : ℝ) < q.den)]
      have : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [this]
      exact div_le_self (by positivity) h1
    have h2 : q.num.natAbs < 2 ^ L := by
      have : Nat.size q.num.natAbs ≤ L := by unfold bitSize at hL; omega
      calc _ < 2 ^ Nat.size _ := Nat.lt_size_self _
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) this
    calc |(q : ℝ)| ≤ q.num.natAbs := hnum
      _ ≤ 2 ^ L := by exact_mod_cast h2.le
lemma grid_rat {D : ℕ} (hD : 0 < D) {M v : ℝ} (h : Grid D M v) :
    ∃ q : ℚ, v = q ∧ (q.num.natAbs : ℝ) ≤ M * D ∧ q.den ≤ D := by
  obtain ⟨N, hv, hM⟩ := h
  set q : ℚ := (N : ℚ) / D with hqdef
  have hvq : v = q := by rw [hv, hqdef]; push_cast; rfl
  have hdD : q.den ≤ D := by
    have hqe : Rat.divInt N D = q := by rw [Rat.divInt_eq_div, hqdef, Int.cast_natCast]
    have := Rat.den_dvd N D
    rw [hqe] at this
    have := Int.le_of_dvd (by exact_mod_cast hD) this
    exact_mod_cast this
  refine ⟨q, hvq, ?_, ?_⟩
  · have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have e : (q.num : ℝ) = (q : ℝ) * q.den := by rw [Rat.cast_def]; field_simp
    have : (q.num.natAbs : ℝ) = |(q.num : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this, e, abs_mul, ← hvq, abs_of_nonneg (by positivity : (0:ℝ) ≤ q.den)]
    have : (q.den : ℝ) ≤ D := by exact_mod_cast hdD
    exact mul_le_mul hM this (by positivity) ((abs_nonneg _).trans hM)
  · exact hdD
lemma bitSize_of_grid {D L t : ℕ} (hD : 0 < D) (hDL : D ≤ 2 ^ L * 2 ^ t) {v : ℝ}
    (h : Grid D (2 ^ L * 4 ^ t) v) : ∃ q : ℚ, v = q ∧ bitSize q ≤ 3 * L + 4 * t + 2 := by
  obtain ⟨q, hq, hnum, hden⟩ := grid_rat hD h
  have h4 : (4 : ℕ) ^ t = 2 ^ (2 * t) := by rw [pow_mul]; norm_num
  have hn : q.num.natAbs ≤ 2 ^ (2 * L + 3 * t) := by
    have h1 : q.num.natAbs ≤ 2 ^ L * 4 ^ t * D := by exact_mod_cast hnum
    calc q.num.natAbs ≤ 2 ^ L * 4 ^ t * D := h1
      _ ≤ 2 ^ L * 4 ^ t * (2 ^ L * 2 ^ t) := Nat.mul_le_mul_left _ hDL
      _ = 2 ^ (2 * L + 3 * t) := by rw [h4, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  have hs1 : Nat.size q.num.natAbs ≤ 2 * L + 3 * t + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt hn (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hs2 : Nat.size q.den ≤ L + t + 1 := by
    apply Nat.size_le.2
    calc q.den ≤ 2 ^ L * 2 ^ t := hden.trans hDL
      _ = 2 ^ (L + t) := (pow_add _ _ _).symm
      _ < 2 ^ (L + t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact ⟨q, hq, by unfold bitSize; omega⟩
lemma den_le_pow (q : ℚ) : q.den ≤ 2 ^ bitSize q :=
  (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) (by unfold bitSize; omega))
variable {U V : Type*} [Fintype U] [Fintype V]
lemma prod_den_le {ι : Type*} [Fintype ι] (g : ι → ℚ) :
    ∏ i, (g i).den ≤ 2 ^ ∑ i, bitSize (g i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun i _ => den_le_pow (g i)
lemma run_bits {a : U → V → ℝ} (f : ℕ → AlgState U V) (k : ℕ)
    (h0 : IsInitial .up a (f 0)) (hstep : ∀ t < k, LeximinStep a (f t) (f (t + 1)))
    (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)) (haq : ∀ i j, a i j = (aq i j : ℝ))
    (hp0 : (f 0).pay = ((fun i => (p0.1 i : ℝ)), (fun j => (p0.2 j : ℝ)))) :
    ∀ t ≤ k, ∀ o, ∃ q : ℚ, val (f t).pay (f t).clock o = q ∧
      bitSize q ≤ 3 * inputBitSize aq p0 + 4 * t + 2 := by
  set L := inputBitSize aq p0
  set D0 := (∏ i, ∏ j, (aq i j).den) * (∏ i, (p0.1 i).den) * (∏ j, (p0.2 j).den) with hD0
  have hD0pos : 0 < D0 := by
    apply Nat.mul_pos (Nat.mul_pos _ _) _
    · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (aq i j).den_pos
    · exact Finset.prod_pos fun i _ => (p0.1 i).den_pos
    · exact Finset.prod_pos fun j _ => (p0.2 j).den_pos
  have hD0L : D0 ≤ 2 ^ L := by
    have e1 : ∏ i, ∏ j, (aq i j).den ≤ 2 ^ ∑ i, ∑ j, bitSize (aq i j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod' fun i _ => prod_den_le (aq i)
    have e2 := prod_den_le p0.1
    have e3 := prod_den_le p0.2
    calc D0 ≤ 2 ^ (∑ i, ∑ j, bitSize (aq i j)) * 2 ^ (∑ i, bitSize (p0.1 i)) *
          2 ^ (∑ j, bitSize (p0.2 j)) := Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3
      _ = 2 ^ (∑ i, ∑ j, bitSize (aq i j) + ∑ i, bitSize (p0.1 i) + ∑ j, bitSize (p0.2 j)) := by
          rw [pow_add, pow_add]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by unfold L inputBitSize; omega)
  have hD0r : ((D0 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hD0pos.ne'
  have ha : ∀ i j, Grid D0 (2 ^ L) (a i j) := by
    intro i j
    rw [haq]
    refine input_grid _ _ hD0pos ?_ _ ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((Finset.dvd_prod_of_mem (fun j => (aq i j).den) (mem_univ j)).trans
          (Finset.dvd_prod_of_mem (fun i => ∏ j, (aq i j).den) (mem_univ i))) _) _
    · have h1 : bitSize (aq i j) ≤ ∑ j, bitSize (aq i j) :=
        Finset.single_le_sum (f := fun j => bitSize (aq i j)) (fun _ _ => Nat.zero_le _) (mem_univ j)
      have h2 : ∑ j, bitSize (aq i j) ≤ ∑ i, ∑ j, bitSize (aq i j) :=
        Finset.single_le_sum (f := fun i => ∑ j, bitSize (aq i j)) (fun _ _ => Nat.zero_le _)
          (mem_univ i)
      unfold L inputBitSize; omega
  have hp : ∀ x, Grid D0 (2 ^ L) (profit (f 0).pay x) := by
    rintro (i | j)
    · show Grid D0 (2 ^ L) ((f 0).pay.1 i)
      rw [hp0]
      refine input_grid _ _ hD0pos ?_ _ ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun i => (p0.1 i).den) (mem_univ i)) _) _
      · have h1 : bitSize (p0.1 i) ≤ ∑ i, bitSize (p0.1 i) :=
          Finset.single_le_sum (f := fun i => bitSize (p0.1 i)) (fun _ _ => Nat.zero_le _)
            (mem_univ i)
        unfold L inputBitSize; omega
    · show Grid D0 (2 ^ L) ((f 0).pay.2 j)
      rw [hp0]
      refine input_grid _ _ hD0pos ?_ _ ?_
      · exact dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun j => (p0.2 j).den) (mem_univ j)) _
      · have h1 : bitSize (p0.2 j) ≤ ∑ j, bitSize (p0.2 j) :=
          Finset.single_le_sum (f := fun j => bitSize (p0.2 j)) (fun _ _ => Nat.zero_le _)
            (mem_univ j)
        unfold L inputBitSize; omega
  have hinit : ∀ o, Grid D0 (2 ^ L) (val (f 0).pay (f 0).clock o) := by
    rintro (_ | x)
    · obtain ⟨⟨x, -, -, hx⟩, -⟩ := h0.2.1
      show Grid D0 (2 ^ L) (f 0).clock
      rw [← hx]; exact hp x
    · exact hp x
  have key : ∀ t ≤ k, ∀ o, Grid (D0 * 2 ^ t) (2 ^ L * 4 ^ t) (val (f t).pay (f t).clock o) := by
    intro t
    induction t with
    | zero => intro _; simpa using hinit
    | succ t ih =>
      intro ht
      have hs := ih (by omega)
      have hD : ((D0 * 2 ^ t : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      have := step_grid (hstep t (by omega)) hD (fun i j => (ha i j).pow t) hs
      rw [show D0 * 2 ^ (t + 1) = D0 * 2 ^ t * 2 by ring,
        show (2 : ℝ) ^ L * 4 ^ (t + 1) = 4 * (2 ^ L * 4 ^ t) by ring]
      exact this
  intro t ht o
  exact bitSize_of_grid (Nat.mul_pos hD0pos (by positivity)) (Nat.mul_le_mul_right _ hD0L)
    (key t ht o)
end FCI9
open FairCoreImputations in
theorem t9_solution_run1 : ∃ C : ℕ, ∀ (U V : Type) [Fintype U] [Fintype V] (a : U → V → ℝ),
    (∀ i j, 0 ≤ a i j) →
    ∀ (f : ℕ → AlgState U V) (k : ℕ), IsInitial .up a (f 0) →
      (∀ t < k, LeximinStep a (f t) (f (t + 1))) →
      runCost a k ≤ C * numEdges a * numVertices U V ^ 3 ∧
      ∀ (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)), (∀ i j, a i j = (aq i j : ℝ)) →
        (f 0).pay = ((fun i => (p0.1 i : ℝ)), (fun j => (p0.2 j : ℝ))) →
        ∀ t ≤ k,
          (∀ x, ∃ q : ℚ, profit (f t).pay x = (q : ℝ) ∧
            bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C) ∧
          ∃ q : ℚ, (f t).clock = (q : ℝ) ∧ bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C := by
  refine ⟨100, ?_⟩
  intro U V _ _ a ha f k h0 hstep
  refine ⟨(FCI9.cost_bound ha f k h0 hstep).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))), ?_⟩
  intro aq p0 haq hp0 t ht
  have hk := (FCI9.run_length f k h0 hstep).trans (FCI9.Psi_le .up a (f 0))
  have hN : Fintype.card (U ⊕ V) = numVertices U V := by
    unfold numVertices; exact Fintype.card_sum
  rw [hN] at hk
  set L := inputBitSize aq p0
  have hNL : numVertices U V ≤ L := by unfold L inputBitSize; omega
  have hbound : 3 * L + 4 * t + 2 ≤ 100 * (L + 1) ^ 100 := by
    have h1 : 3 * L + 4 * t + 2 ≤ 19 * (L + 1) ^ 2 := by
      have : t ≤ 2 * ((L + 1) * L + L) + 1 := by
        have := Nat.mul_le_mul hNL (Nat.add_le_add_right hNL 1)
        nlinarith
      nlinarith
    have h2 : (L + 1) ^ 2 ≤ (L + 1) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hb := FCI9.run_bits f k h0 hstep aq p0 haq hp0 t ht
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨q, hq, hbq⟩ := hb (some x)
    exact ⟨q, hq, hbq.trans hbound⟩
  · obtain ⟨q, hq, hbq⟩ := hb none
    exact ⟨q, hq, hbq.trans hbound⟩
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations
namespace FCV2
variable {U V : Type*} [Fintype U] [Fintype V]
def Fund (a : U → V → ℝ) (x : U ⊕ V) : Prop := IsFundamentalComponent a (h0Component a x)
def Settled (s : AlgState U V) (x : U ⊕ V) : Prop :=
  s.status x = .frozen ∨ s.status x = .fullyRepaired
def Joins (e : U × V) (u w : U ⊕ V) : Prop :=
  (u = Sum.inl e.1 ∧ w = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ w = Sum.inl e.1)
def OStep (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (σ : Side) (u w : U ⊕ V) : Prop :=
  (∃ e ∈ tightCore a, Joins e u w) ∨ (∃ e ∈ s.T, Joins e u w ∧ sideOf u = decreasingSide d σ)
def OReach (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (σ : Side) : U ⊕ V → U ⊕ V → Prop :=
  Relation.ReflTransGen (OStep d a s σ)
def gval (d : Dir) (σ : Side) (p q : Payoff U V) (x : U ⊕ V) : ℝ :=
  (if sideOf x = σ then 1 else -1) * (d.sgn * (profit q x - profit p x))
def ActiveOKσ (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (x : U ⊕ V) (σ : Side)
    (r : U ⊕ V) : Prop :=
  r ∈ s.comp x ∧ s.comp x ∩ s.root = h0Component a r ∧
    (∃ y ∈ h0Component a r, sideOf y = σ ∧ profit s.pay y = s.clock) ∧
    (∀ y ∈ s.comp x, y ∉ s.root → sideOf y = σ → d.sgn * s.clock < d.sgn * profit s.pay y) ∧
    (∀ y ∈ s.comp x, OReach d a s σ r y)
def ActiveOK (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (x : U ⊕ V) : Prop :=
  ∃ σ r, ActiveOKσ d a s x σ r
def Cert (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (τ : U ⊕ V → ℝ) (ρ : U ⊕ V → ℕ) :
    Prop :=
  ∀ x, Settled s x → d.sgn * τ x ≤ d.sgn * s.clock ∧
    ∀ q ∈ core a, profit q x ≠ profit s.pay x →
      d.sgn * τ x ≤ d.sgn * profit s.pay x ∧
      ∃ y, Settled s y ∧
        ((profit s.pay y = τ x ∧ d.sgn * (profit q y - profit s.pay y) < 0) ∨
         (profit q y ≠ profit s.pay y ∧
            (d.sgn * τ y < d.sgn * τ x ∨ (τ y = τ x ∧ ρ y < ρ x))))
structure Inv (d : Dir) (a : U → V → ℝ) (s : AlgState U V) : Prop where
  core : s.pay ∈ core a
  t0 : tightCore a ⊆ s.T
  tight : ∀ e ∈ s.T, IsFairlyPaid a s.pay e
  homog : ∀ e ∈ s.T, s.status (Sum.inl e.1) = s.status (Sum.inr e.2)
  nonfund : ∀ x, ¬ Fund a x → s.status x = .frozen
  binT : ∀ e ∈ s.T, e ∉ tightCore a → s.status (Sum.inl e.1) ≠ .bin
  level : ∀ x, (s.status x = .bin ∨ s.status x = .active) →
    d.sgn * s.clock ≤ d.sgn * profit s.pay x
  root : ∀ x ∈ s.root, s.status x = .active
  active : ∀ x, s.status x = .active → ActiveOK d a s x
  cert : ∃ τ ρ, Cert d a s τ ρ ∧
    ∀ x, Settled s x → Fund a x → ∃ y, Settled s y ∧ Fund a y ∧ profit s.pay y = τ x
  clock0 : d = .up → 0 ≤ s.clock
noncomputable def settleState (a : U → V → ℝ) (s1 : AlgState U V) (R X : Set (U ⊕ V))
    (st : Status) : AlgState U V :=
  cleanup a (setStatus (setStatus s1 (R \ X) .bin) X st)
def StopAt (d : Dir) (a : U → V → ℝ) (θ : ℝ) (t : AlgState U V) : Prop :=
  ∃ z, t.status z = .active ∧ IsEssential a z ∧ rate d a t z < 0 ∧ profit t.pay z ≤ θ
def stopOf (d : Dir) (a : U → V → ℝ) : Option ℝ → AlgState U V → Prop
  | none => fun _ => False
  | some θ => StopAt d a θ
end FCV2
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations
namespace FCV2
variable {U V : Type*} [Fintype U] [Fintype V]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
section core
variable {a : U → V → ℝ} {p q : Payoff U V}
lemma ba_worth_nonneg (A : Finset U) (B : Finset V) : 0 ≤ worth a A B := by
  unfold worth
  exact le_trans (by simp) (Finset.le_sup' (fun P => ∑ p ∈ P, a p.1 p.2) (empty_mem_matchings A B))
lemma ba_le_worth {A : Finset U} {B : Finset V} {P : Finset (U × V)} (hP : IsMatching A B P) :
    ∑ e ∈ P, a e.1 e.2 ≤ worth a A B := by
  classical
  unfold worth
  have hm : P ∈ matchings A B := by
    unfold matchings
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hP.1, hP⟩
  exact Finset.le_sup' (fun P => ∑ p ∈ P, a p.1 p.2) hm
lemma core_nonneg (hp : p ∈ core a) (x : U ⊕ V) : 0 ≤ profit p x := by
  classical
  rcases x with i | j
  · have := hp.2 {i} ∅
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero] at this
    exact le_trans (ba_worth_nonneg _ _) this
  · have := hp.2 ∅ {j}
    simp only [Finset.sum_singleton, Finset.sum_empty, zero_add] at this
    exact le_trans (ba_worth_nonneg _ _) this
lemma core_edge (hp : p ∈ core a) (i : U) (j : V) : a i j ≤ p.1 i + p.2 j := by
  classical
  have h1 : IsMatching {i} {j} {(i, j)} := by
    refine ⟨by simp, ?_, ?_⟩ <;> simp
  have := ba_le_worth (a := a) h1
  have h2 := hp.2 {i} {j}
  simp only [Finset.sum_singleton] at this h2
  linarith
lemma ba_sum_fst [DecidableEq U] {A : Finset U} {B : Finset V} {P : Finset (U × V)} (hP : IsMatching A B P)
    (u : U → ℝ) : ∑ e ∈ P, u e.1 = ∑ i ∈ P.image Prod.fst, u i := by
  classical
  rw [Finset.sum_image]
  intro x hx y hy h
  exact hP.2.1 x hx y hy h
lemma ba_sum_snd [DecidableEq V] {A : Finset U} {B : Finset V} {P : Finset (U × V)} (hP : IsMatching A B P)
    (v : V → ℝ) : ∑ e ∈ P, v e.2 = ∑ j ∈ P.image Prod.snd, v j := by
  classical
  rw [Finset.sum_image]
  intro x hx y hy h
  exact hP.2.2 x hx y hy h
lemma ba_matching_sum_le {A : Finset U} {B : Finset V} {P : Finset (U × V)} (hP : IsMatching A B P)
    (hnn : ∀ x, 0 ≤ profit p x) :
    ∑ e ∈ P, (p.1 e.1 + p.2 e.2) ≤ ∑ i ∈ A, p.1 i + ∑ j ∈ B, p.2 j := by
  classical
  rw [Finset.sum_add_distrib, ba_sum_fst hP, ba_sum_snd hP]
  have h1 : P.image Prod.fst ⊆ A := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
    exact (Finset.mem_product.1 (hP.1 he)).1
  have h2 : P.image Prod.snd ⊆ B := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj
    exact (Finset.mem_product.1 (hP.1 he)).2
  have h3 : ∑ i ∈ P.image Prod.fst, p.1 i ≤ ∑ i ∈ A, p.1 i :=
    Finset.sum_le_sum_of_subset_of_nonneg h1 (fun i _ _ => hnn (Sum.inl i))
  have h4 : ∑ j ∈ P.image Prod.snd, p.2 j ≤ ∑ j ∈ B, p.2 j :=
    Finset.sum_le_sum_of_subset_of_nonneg h2 (fun j _ _ => hnn (Sum.inr j))
  linarith
lemma core_sum (hp : p ∈ core a) : ∑ i, p.1 i + ∑ j, p.2 j = worth a univ univ := hp.1
lemma mem_core_of (hnn : ∀ x, 0 ≤ profit p x) (hedge : ∀ i j, a i j ≤ p.1 i + p.2 j)
    (hsum : ∑ i, p.1 i + ∑ j, p.2 j = worth a univ univ) : p ∈ core a := by
  classical
  refine ⟨hsum, fun A B => ?_⟩
  unfold worth
  apply Finset.sup'_le
  intro P hP
  unfold matchings at hP
  rw [Finset.mem_filter] at hP
  calc ∑ e ∈ P, a e.1 e.2 ≤ ∑ e ∈ P, (p.1 e.1 + p.2 e.2) :=
        Finset.sum_le_sum fun e _ => hedge e.1 e.2
    _ ≤ _ := ba_matching_sum_le hP.2 hnn
lemma exists_maxMatching (ha : ∀ i j, 0 ≤ a i j) : ∃ P, IsMaxWeightMatching a P := by
  classical
  obtain ⟨P, hP, heq⟩ := Finset.exists_mem_eq_sup' (s := matchings (univ : Finset U) (univ : Finset V))
    ⟨∅, empty_mem_matchings _ _⟩ (fun P => ∑ p ∈ P, a p.1 p.2)
  unfold matchings at hP
  rw [Finset.mem_filter] at hP
  have hm := hP.2
  refine ⟨P.filter (fun e => 0 < a e.1 e.2), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e _; simp
  · intro x hx y hy h; exact hm.2.1 x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 h
  · intro x hx y hy h; exact hm.2.2 x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 h
  · intro e he
    unfold edges
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.1 he).2
  · unfold weight
    rw [Finset.sum_filter_of_ne]
    · unfold worth; rw [heq]
    · intro e _ h; exact lt_of_le_of_ne (ha _ _) (Ne.symm h)
lemma tight_of_core (ha : ∀ i j, 0 ≤ a i j) (hp : p ∈ core a) {e : U × V}
    (he : e ∈ tightCore a) : IsFairlyPaid a p e := by
  classical
  unfold tightCore at he
  obtain ⟨-, P, hP, heP⟩ := Finset.mem_filter.1 he
  have h1 : ∑ f ∈ P, (p.1 f.1 + p.2 f.2) ≤ ∑ i, p.1 i + ∑ j, p.2 j :=
    ba_matching_sum_le hP.1 (core_nonneg hp)
  have h2 : weight a P = ∑ i, p.1 i + ∑ j, p.2 j := by rw [hP.2.2, hp.1]
  unfold weight at h2
  have h3 : ∑ f ∈ P, (p.1 f.1 + p.2 f.2 - a f.1 f.2) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib]; linarith
    · exact Finset.sum_nonneg fun f _ => by linarith [core_edge hp f.1 f.2]
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => by linarith [core_edge hp f.1 f.2])).1 h3 e heP
  unfold IsFairlyPaid; linarith
lemma zero_of_not_essential (ha : ∀ i j, 0 ≤ a i j) (hp : p ∈ core a) {x : U ⊕ V}
    (hx : ¬ IsEssential a x) : profit p x = 0 := by
  classical
  unfold IsEssential at hx
  push Not at hx
  obtain ⟨P, hP, hnm⟩ := hx
  have hm := hP.1
  have hw : weight a P = ∑ i, p.1 i + ∑ j, p.2 j := by rw [hP.2.2, hp.1]
  unfold weight at hw
  have hle : ∑ f ∈ P, a f.1 f.2 ≤ ∑ f ∈ P, (p.1 f.1 + p.2 f.2) :=
    Finset.sum_le_sum fun f _ => core_edge hp f.1 f.2
  rw [Finset.sum_add_distrib, ba_sum_fst hm, ba_sum_snd hm] at hle
  have hnn := core_nonneg hp
  apply le_antisymm _ (hnn x)
  rcases x with i | j
  · have hi : i ∉ P.image Prod.fst := by
      intro h
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      exact hnm ⟨f, hf, Or.inl rfl⟩
    have h3 : p.1 i + ∑ k ∈ P.image Prod.fst, p.1 k ≤ ∑ k, p.1 k := by
      rw [← Finset.sum_insert hi]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => hnn (Sum.inl k))
    have h4 : ∑ k ∈ P.image Prod.snd, p.2 k ≤ ∑ k, p.2 k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hnn (Sum.inr k))
    show p.1 i ≤ 0
    linarith
  · have hj : j ∉ P.image Prod.snd := by
      intro h
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      exact hnm ⟨f, hf, Or.inr rfl⟩
    have h3 : p.2 j + ∑ k ∈ P.image Prod.snd, p.2 k ≤ ∑ k, p.2 k := by
      rw [← Finset.sum_insert hj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => hnn (Sum.inr k))
    have h4 : ∑ k ∈ P.image Prod.fst, p.1 k ≤ ∑ k, p.1 k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hnn (Sum.inl k))
    show p.2 j ≤ 0
    linarith
lemma essential_of_fund (ha : ∀ i j, 0 ≤ a i j) {x : U ⊕ V} (hx : Fund a x) :
    IsEssential a x := by
  by_contra hne
  apply hx
  intro p hp q hq y hy
  have hS : ∀ e ∈ tightCore a, (Sum.inl e.1 ∈ {w | profit p w = profit q w} ↔
      Sum.inr e.2 ∈ {w | profit p w = profit q w}) := by
    intro e he
    have h1 := tight_of_core ha hp he
    have h2 := tight_of_core ha hq he
    unfold IsFairlyPaid at h1 h2
    simp only [Set.mem_ofPred_eq, profit, Sum.elim_inl, Sum.elim_inr]
    constructor <;> intro h <;> linarith
  have := (FCI9.closed_reach _ hS hy).1
  exact this (by
    show profit p x = profit q x
    rw [zero_of_not_essential ha hp hne, zero_of_not_essential ha hq hne])
lemma h0_eq_of_mem {x y : U ⊕ V} (hy : y ∈ h0Component a x) :
    h0Component a y = h0Component a x := by
  ext z
  exact ⟨fun h => SimpleGraph.Reachable.trans hy h, fun h => SimpleGraph.Reachable.trans hy.symm h⟩
lemma mem_h0_self (x : U ⊕ V) : x ∈ h0Component a x := SimpleGraph.Reachable.refl _
lemma fund_of_mem_h0 {x y : U ⊕ V} (hy : y ∈ h0Component a x) : Fund a y ↔ Fund a x := by
  unfold Fund; rw [h0_eq_of_mem hy]
lemma const_of_not_fund {x : U ⊕ V} (hx : ¬ Fund a x) (hp : p ∈ core a) (hq : q ∈ core a) :
    profit p x = profit q x := by
  unfold Fund IsFundamentalComponent at hx
  exact (not_not.1 hx) p hp q hq x (mem_h0_self x)
lemma fund_edge (ha : ∀ i j, 0 ≤ a i j) {x : U ⊕ V} (hx : Fund a x) :
    ∃ e ∈ tightCore a, Sum.inl e.1 ∈ h0Component a x ∧ Sum.inr e.2 ∈ h0Component a x := by
  classical
  obtain ⟨P, hP⟩ := exists_maxMatching ha
  obtain ⟨e, heP, hxe⟩ := essential_of_fund ha hx P hP
  have he : e ∈ tightCore a := by
    unfold tightCore
    exact Finset.mem_filter.2 ⟨hP.2.1 heP, P, hP, heP⟩
  have hr := FCI9.reach_of_mem he
  refine ⟨e, he, ?_⟩
  rcases hxe with rfl | rfl
  · exact ⟨mem_h0_self _, hr⟩
  · exact ⟨hr.symm, mem_h0_self _⟩
lemma fund_side (ha : ∀ i j, 0 ≤ a i j) {x : U ⊕ V} (hx : Fund a x) (σ : Side) :
    ∃ y ∈ h0Component a x, sideOf y = σ := by
  obtain ⟨e, -, h1, h2⟩ := fund_edge ha hx
  cases σ
  · exact ⟨_, h1, rfl⟩
  · exact ⟨_, h2, rfl⟩
lemma le_maxEdgeWeight (i : U) (j : V) : a i j ≤ maxEdgeWeight a := by
  unfold maxEdgeWeight
  exact le_ciSup (f := fun e : U × V => a e.1 e.2) (Set.finite_range _).bddAbove (i, j)
lemma sum_profit_eq_matching (ha : ∀ i j, 0 ≤ a i j) (P : Finset (U × V))
    (hP : IsMaxWeightMatching a P) (f : U ⊕ V → ℝ) (hf : ∀ x, ¬ IsEssential a x → f x = 0) :
    ∑ i, f (Sum.inl i) + ∑ j, f (Sum.inr j) = ∑ e ∈ P, (f (Sum.inl e.1) + f (Sum.inr e.2)) := by
  classical
  rw [Finset.sum_add_distrib, ba_sum_fst hP.1 (fun i => f (Sum.inl i)),
    ba_sum_snd hP.1 (fun j => f (Sum.inr j))]
  congr 1
  · symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    apply hf
    intro hess
    obtain ⟨e, he, h⟩ := hess P hP
    rcases h with h | h
    · exact hi (Finset.mem_image.2 ⟨e, he, (Sum.inl_injective h).symm⟩)
    · exact Sum.inl_ne_inr h
  · symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    apply hf
    intro hess
    obtain ⟨e, he, h⟩ := hess P hP
    rcases h with h | h
    · exact Sum.inr_ne_inl h
    · exact hj (Finset.mem_image.2 ⟨e, he, (Sum.inr_injective h).symm⟩)
end core
section graph
variable {a : U → V → ℝ}
lemma comp_eq_of_mem {T : Finset (U × V)} {x y : U ⊕ V} (hy : y ∈ compOf T x) :
    compOf T y = compOf T x := by
  ext z
  exact ⟨fun h => SimpleGraph.Reachable.trans hy h, fun h => SimpleGraph.Reachable.trans hy.symm h⟩
lemma mem_comp_self' (T : Finset (U × V)) (x : U ⊕ V) : x ∈ compOf T x :=
  SimpleGraph.Reachable.refl _
lemma h0_sub_comp {T : Finset (U × V)} (hT : tightCore a ⊆ T) (x : U ⊕ V) :
    h0Component a x ⊆ compOf T x := fun _ hy => FCI9.reach_mono hT hy
lemma joins_mem_comp {T : Finset (U × V)} {e : U × V} (he : e ∈ T) {u w : U ⊕ V}
    (h : Joins e u w) : w ∈ compOf T u := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact FCI9.reach_of_mem he
  · exact (FCI9.reach_of_mem he).symm
lemma induce_connected_of_reach {α : Type*} {G : SimpleGraph α} {S : Set α} {r : α} (hr : r ∈ S)
    (h : ∀ y ∈ S, Relation.ReflTransGen (fun u w => G.Adj u w ∧ u ∈ S ∧ w ∈ S) r y) :
    (G.induce S).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨r, hr⟩, ?_⟩
  rintro ⟨y, hy⟩
  have key : ∀ y, Relation.ReflTransGen (fun u w => G.Adj u w ∧ u ∈ S ∧ w ∈ S) r y →
      ∀ hy : y ∈ S, (G.induce S).Reachable ⟨r, hr⟩ ⟨y, hy⟩ := by
    intro y hry
    induction hry with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      intro hc
      refine (ih hbc.2.1).trans ?_
      apply SimpleGraph.Adj.reachable
      simpa using hbc.1
  exact key y (h y hy) hy
lemma minSubtree_subset {T : Finset (U × V)} {R req A : Set (U ⊕ V)} (hA : req ⊆ A)
    (hAR : A ⊆ R) (hcl : ∀ x ∈ A, h0Component a x ⊆ A) (hconn : ((graphOf T).induce A).Connected) :
    minSubtree a T R req ⊆ A :=
  Set.sInter_subset_of_mem ⟨hA, hAR, hcl, hconn⟩
lemma minSubtree_props {T : Finset (U × V)} {R req A : Set (U ⊕ V)} (hA : req ⊆ A)
    (hAR : A ⊆ R) (hcl : ∀ x ∈ A, h0Component a x ⊆ A) (hconn : ((graphOf T).induce A).Connected) :
    req ⊆ minSubtree a T R req ∧ minSubtree a T R req ⊆ R ∧
      ∀ x ∈ minSubtree a T R req, h0Component a x ⊆ minSubtree a T R req := by
  refine ⟨FCI9.minSubtree_req a T R req,
    (minSubtree_subset hA hAR hcl hconn).trans hAR, ?_⟩
  intro x hx
  apply Set.subset_sInter
  intro X hX
  exact hX.2.2.1 x (Set.mem_sInter.1 hx X hX)
end graph
section oreach
variable {d : Dir} {a : U → V → ℝ} {s : AlgState U V} {σ : Side}
lemma oreach_of_h0 {x y : U ⊕ V} (hy : y ∈ h0Component a x) : OReach d a s σ x y := by
  obtain ⟨p⟩ := hy
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons hadj _ ih =>
    refine Relation.ReflTransGen.head ?_ ih
    obtain ⟨e, he, h⟩ := FCI9.adj_graphOf hadj
    exact Or.inl ⟨e, he, h⟩
lemma oreach_mem_comp (hT : tightCore a ⊆ s.T) {x y : U ⊕ V} (h : OReach d a s σ x y) :
    y ∈ s.comp x := by
  induction h with
  | refl => exact mem_comp_self' _ _
  | @tail b c _ hbc ih =>
    have : c ∈ compOf s.T b := by
      rcases hbc with ⟨e, he, hj⟩ | ⟨e, he, hj, -⟩
      · exact joins_mem_comp (hT he) hj
      · exact joins_mem_comp he hj
    exact SimpleGraph.Reachable.trans ih this
lemma oreach_transfer {s' : AlgState U V} {x y : U ⊕ V} (hT0 : tightCore a ⊆ s.T)
    (hT : ∀ e ∈ s.T, Sum.inl e.1 ∈ compOf s.T x → e ∈ s'.T) (h : OReach d a s σ x y) :
    OReach d a s' σ x y := by
  have hmem := oreach_mem_comp hT0 h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hxb hbc ih =>
    have hb : b ∈ compOf s.T x := oreach_mem_comp hT0 hxb
    refine Relation.ReflTransGen.tail (ih hb) ?_
    rcases hbc with ⟨e, he, hj⟩ | ⟨e, he, hj, hs⟩
    · exact Or.inl ⟨e, he, hj⟩
    · refine Or.inr ⟨e, hT e he ?_, hj, hs⟩
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb
      · exact hmem
lemma gval_opp (p q : Payoff U V) (x : U ⊕ V) : gval d σ.opp p q x = - gval d σ p q x := by
  unfold gval
  rcases x with i | j <;> cases σ <;> simp [sideOf, Side.opp]
lemma gval_of_side {p q : Payoff U V} {x : U ⊕ V} (hx : sideOf x = σ) :
    gval d σ p q x = d.sgn * (profit q x - profit p x) := by
  unfold gval; simp [hx]
lemma gval_of_not_side {p q : Payoff U V} {x : U ⊕ V} (hx : sideOf x ≠ σ) :
    gval d σ p q x = - (d.sgn * (profit q x - profit p x)) := by
  unfold gval; simp [hx]
lemma gval_hop {p q : Payoff U V} (hq : q ∈ core a) {e : U × V} (he : IsFairlyPaid a p e)
    {u w : U ⊕ V} (hj : Joins e u w) (hu : sideOf u = decreasingSide d σ) :
    gval d σ p q u ≤ gval d σ p q w := by
  have h1 := core_edge hq e.1 e.2
  unfold IsFairlyPaid at he
  unfold gval
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases d <;> cases σ <;>
    simp [sideOf, decreasingSide, Side.opp, profit, Dir.sgn] at hu ⊢ <;> linarith
lemma gval_t0 (ha : ∀ i j, 0 ≤ a i j) {p q : Payoff U V} (hp : p ∈ core a) (hq : q ∈ core a)
    {e : U × V} (he : e ∈ tightCore a) {u w : U ⊕ V} (hj : Joins e u w) :
    gval d σ p q u = gval d σ p q w := by
  have h1 := tight_of_core ha hp he
  have h2 := tight_of_core ha hq he
  unfold IsFairlyPaid at h1 h2
  unfold gval
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases d <;> cases σ <;>
    simp [sideOf, profit, Dir.sgn] <;> linarith
lemma gval_mono (ha : ∀ i j, 0 ≤ a i j) (htight : ∀ e ∈ s.T, IsFairlyPaid a s.pay e)
    (hp : s.pay ∈ core a) {q : Payoff U V} (hq : q ∈ core a) {x y : U ⊕ V}
    (h : OReach d a s σ x y) : gval d σ s.pay q x ≤ gval d σ s.pay q y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    refine ih.trans ?_
    rcases hbc with ⟨e, he, hj⟩ | ⟨e, he, hj, hs⟩
    · exact (gval_t0 ha hp hq he hj).le
    · exact gval_hop hq (htight e he) hj hs
lemma gval_h0 (ha : ∀ i j, 0 ≤ a i j) {p q : Payoff U V} (hp : p ∈ core a) (hq : q ∈ core a)
    {x y : U ⊕ V} (hy : y ∈ h0Component a x) : gval d σ p q x = gval d σ p q y := by
  have hS : ∀ e ∈ tightCore a, (Sum.inl e.1 ∈ {w | gval d σ p q w = gval d σ p q x} ↔
      Sum.inr e.2 ∈ {w | gval d σ p q w = gval d σ p q x}) := by
    intro e he
    have := gval_t0 (d := d) (σ := σ) ha hp hq he (Or.inl ⟨rfl, rfl⟩)
    simp only [Set.mem_ofPred_eq, this]
  exact ((FCI9.closed_reach _ hS hy).1 rfl).symm
end oreach
section inv
variable {d : Dir} {a : U → V → ℝ} {s : AlgState U V}
lemma Inv.status_comp (hI : Inv d a s) {x y : U ⊕ V} (hy : y ∈ s.comp x) :
    s.status y = s.status x := by
  have hS : ∀ e ∈ s.T, (Sum.inl e.1 ∈ {w | s.status w = s.status x} ↔
      Sum.inr e.2 ∈ {w | s.status w = s.status x}) := by
    intro e he
    simp only [Set.mem_ofPred_eq, hI.homog e he]
  exact (FCI9.closed_reach _ hS hy).1 rfl
lemma Inv.fund_of_ne (hI : Inv d a s) {x : U ⊕ V} (hx : s.status x ≠ .frozen) : Fund a x := by
  by_contra h; exact hx (hI.nonfund x h)
lemma Inv.bin_comp (hI : Inv d a s) {x : U ⊕ V} (hx : s.status x = .bin) :
    s.comp x = h0Component a x := by
  apply Set.Subset.antisymm
  · intro y hy
    have hS : ∀ e ∈ s.T, (Sum.inl e.1 ∈ {w | s.status w = .bin} ↔
        Sum.inr e.2 ∈ {w | s.status w = .bin}) := by
      intro e he
      simp only [Set.mem_ofPred_eq, hI.homog e he]
    have hT : ∀ e ∈ s.T, Sum.inl e.1 ∈ {w | s.status w = .bin} → e ∈ tightCore a := by
      intro e he hb
      by_contra hn
      exact hI.binT e he hn hb
    exact FCI9.reach_restrict _ hS hT hx hy
  · exact h0_sub_comp hI.t0 x
lemma Inv.active_extreme (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) {x : U ⊕ V}
    (hx : s.status x = .active) {σ : Side} {r : U ⊕ V} (h : ActiveOKσ d a s x σ r) :
    IsExtremeValue d a s.pay (s.comp x) s.clock ∧ ExtremeOn d a s.pay (s.comp x) σ := by
  obtain ⟨hr, -, ⟨y, hy, hys, hyc⟩, -, -⟩ := h
  have hyx : y ∈ s.comp x := by
    have := h0_sub_comp hI.t0 r hy
    show y ∈ compOf s.T x
    rw [← comp_eq_of_mem (T := s.T) hr]; exact this
  have hye : IsEssential a y := by
    apply essential_of_fund ha
    apply hI.fund_of_ne
    rw [hI.status_comp hyx, hx]; decide
  have hext : IsExtremeValue d a s.pay (s.comp x) s.clock :=
    ⟨⟨y, hyx, hye, hyc⟩, fun z hz _ => hI.level z (Or.inr (by rw [hI.status_comp hz, hx]))⟩
  exact ⟨hext, ⟨s.clock, hext, y, hyx, hys, hye, hyc⟩⟩
lemma Inv.orient (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) {x : U ⊕ V}
    (hx : s.status x = .active) {σ σ' : Side} {r : U ⊕ V} (h : ActiveOKσ d a s x σ r)
    (h' : ExtremeOnlyOn d a s.pay (s.comp x) σ') : σ' = σ := by
  have hσ := (hI.active_extreme ha hx h).2
  obtain ⟨-, hn⟩ := h'
  cases σ <;> cases σ' <;> first | rfl | exact absurd hσ hn
lemma Inv.extremeOnly (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) {x : U ⊕ V}
    (hx : s.status x = .active) {σ : Side} {r : U ⊕ V} (h : ActiveOKσ d a s x σ r)
    (hnf : ¬ IsFullyRepaired d a s.pay (s.comp x)) : ExtremeOnlyOn d a s.pay (s.comp x) σ := by
  have hσ := (hI.active_extreme ha hx h).2
  refine ⟨hσ, fun ho => hnf ?_⟩
  cases σ
  · exact ⟨hσ, ho⟩
  · exact ⟨ho, hσ⟩
end inv
end FCV2
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations
namespace FCV2
variable {U V : Type*} [Fintype U] [Fintype V]
section settle_helpers
variable {a : U → V → ℝ}
lemma st_status_X (s1 : AlgState U V) {R X : Set (U ⊕ V)} {st : Status} {y : U ⊕ V}
    (hy : y ∈ X) : (settleState a s1 R X st).status y = st := by
  simp [settleState, cleanup, setStatus, hy]
lemma st_status_RX (s1 : AlgState U V) {R X : Set (U ⊕ V)} {st : Status} {y : U ⊕ V}
    (hyR : y ∈ R) (hyX : y ∉ X) : (settleState a s1 R X st).status y = .bin := by
  simp [settleState, cleanup, setStatus, hyR, hyX]
lemma st_status_out (s1 : AlgState U V) {R X : Set (U ⊕ V)} {st : Status} {y : U ⊕ V}
    (hyR : y ∉ R) (hyX : y ∉ X) : (settleState a s1 R X st).status y = s1.status y := by
  simp [settleState, cleanup, setStatus, hyR, hyX]
lemma st_mem_T (s1 : AlgState U V) (R X : Set (U ⊕ V)) (st : Status) (e : U × V) :
    e ∈ (settleState a s1 R X st).T ↔ e ∈ s1.T ∧ (e ∈ tightCore a ∨
      ((settleState a s1 R X st).status (Sum.inl e.1) ≠ .bin ∧
        (settleState a s1 R X st).status (Sum.inr e.2) ≠ .bin)) := by
  unfold settleState cleanup
  simp only [Finset.mem_filter]
  exact Iff.rfl
lemma st_mem_root (s1 : AlgState U V) (R X : Set (U ⊕ V)) (st : Status) (x : U ⊕ V) :
    x ∈ (settleState a s1 R X st).root ↔ x ∈ s1.root ∧
      (settleState a s1 R X st).status x = .active := by
  unfold settleState cleanup
  exact Iff.rfl
lemma st_comp_closed (T : Finset (U × V)) (x : U ⊕ V) :
    ∀ e ∈ T, (Sum.inl e.1 ∈ compOf T x ↔ Sum.inr e.2 ∈ compOf T x) := by
  intro e he
  constructor
  · intro h; exact SimpleGraph.Reachable.trans h (FCI9.reach_of_mem he)
  · intro h; exact SimpleGraph.Reachable.trans h (FCI9.reach_of_mem he).symm
lemma st_sgn_inj {d : Dir} {x y : ℝ} (h : d.sgn * x = d.sgn * y) : x = y := by
  cases d <;> simp only [Dir.sgn] at h <;> linarith
lemma st_t0_h0 {e : U × V} (he : e ∈ tightCore a) :
    Sum.inr e.2 ∈ h0Component a (Sum.inl e.1) := FCI9.reach_of_mem he
lemma st_t0_h0' {e : U × V} (he : e ∈ tightCore a) :
    Sum.inl e.1 ∈ h0Component a (Sum.inr e.2) := (FCI9.reach_of_mem he).symm
end settle_helpers
theorem inv_settle {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s s1 : AlgState U V}
    (hI : Inv d a s) (hp : s1.pay = s.pay) (hc : s1.clock = s.clock)
    (hst1 : s1.status = s.status) (hr1 : s1.root = s.root) (hT1 : s.T ⊆ s1.T)
    {R X : Set (U ⊕ V)} {st : Status}
    (hT1' : ∀ e ∈ s1.T, e ∉ s.T → IsFairlyPaid a s.pay e ∧ Sum.inl e.1 ∈ R ∧ Sum.inr e.2 ∈ R)
    (hst : st = .frozen ∨ st = .fullyRepaired)
    (z0 : U ⊕ V) (hz0 : s.status z0 = .active) (hR : R = compOf s1.T z0)
    (hRst : ∀ y ∈ R, s.status y = .active ∨ (y ∈ X ∧ s.status y = st))
    (hXR : X ⊆ R) (hXcl : ∀ y ∈ X, h0Component a y ⊆ X)
    (hcert : ∀ x ∈ X, s.status x = .active → ∀ q ∈ core a, profit q x ≠ profit s.pay x →
        ∃ y, (Settled s y ∧ profit q y ≠ profit s.pay y) ∨
          (y ∈ X ∧ s.status y = .active ∧ profit s.pay y = s.clock ∧
            d.sgn * (profit q y - profit s.pay y) < 0))
    (hroot : ∃ y ∈ X, s.status y = .active ∧ profit s.pay y = s.clock) :
    Inv d a (settleState a s1 R X st) := by
  classical
  have hpay : (settleState a s1 R X st).pay = s.pay := hp
  have hclock : (settleState a s1 R X st).clock = s.clock := hc
  have hRcl : ∀ e ∈ s1.T, (Sum.inl e.1 ∈ R ↔ Sum.inr e.2 ∈ R) := by
    rw [hR]; exact st_comp_closed s1.T z0
  have hstX : ∀ y ∈ X, (settleState a s1 R X st).status y = st :=
    fun y hy => st_status_X s1 hy
  have hstRX : ∀ y ∈ R, y ∉ X → (settleState a s1 R X st).status y = .bin :=
    fun y hy hy' => st_status_RX s1 hy hy'
  have hstout : ∀ y ∉ R, (settleState a s1 R X st).status y = s.status y := by
    intro y hy
    rw [st_status_out s1 hy (fun h => hy (hXR h)), hst1]
  have hTsub : ∀ e ∈ (settleState a s1 R X st).T, e ∈ s1.T :=
    fun e he => ((st_mem_T s1 R X st e).1 he).1
  have hout_sT : ∀ e ∈ s1.T, Sum.inl e.1 ∉ R → e ∈ s.T := by
    intro e he hl
    by_contra h
    exact hl (hT1' e he h).2.1
  have hst_nb : st ≠ .bin ∧ st ≠ .active := by
    rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine
    { core := ?_, t0 := ?_, tight := ?_, homog := ?_, nonfund := ?_, binT := ?_, level := ?_,
      root := ?_, active := ?_, cert := ?_, clock0 := ?_ }
  · rw [hpay]; exact hI.core
  · intro e he
    exact (st_mem_T s1 R X st e).2 ⟨hT1 (hI.t0 he), Or.inl he⟩
  · intro e he
    rw [hpay]
    by_cases h : e ∈ s.T
    · exact hI.tight e h
    · exact (hT1' e (hTsub e he) h).1
  · intro e he
    have he1 := hTsub e he
    by_cases hl : Sum.inl e.1 ∈ R
    · have hr : Sum.inr e.2 ∈ R := (hRcl e he1).1 hl
      by_cases hlX : Sum.inl e.1 ∈ X <;> by_cases hrX : Sum.inr e.2 ∈ X
      · rw [hstX _ hlX, hstX _ hrX]
      · exfalso
        rcases ((st_mem_T s1 R X st e).1 he).2 with h0 | h0
        · exact hrX (hXcl _ hlX (st_t0_h0 h0))
        · exact h0.2 (hstRX _ hr hrX)
      · exfalso
        rcases ((st_mem_T s1 R X st e).1 he).2 with h0 | h0
        · exact hlX (hXcl _ hrX (st_t0_h0' h0))
        · exact h0.1 (hstRX _ hl hlX)
      · rw [hstRX _ hl hlX, hstRX _ hr hrX]
    · have hr : Sum.inr e.2 ∉ R := fun h => hl ((hRcl e he1).2 h)
      rw [hstout _ hl, hstout _ hr]
      exact hI.homog e (hout_sT e he1 hl)
  · intro x hx
    have h0 := hI.nonfund x hx
    by_cases hxR : x ∈ R
    · rcases hRst x hxR with h | ⟨hxX, hxs⟩
      · rw [h] at h0; exact absurd h0 (by decide)
      · rw [hstX x hxX, ← hxs, h0]
    · rw [hstout x hxR, h0]
  · intro e he hT0
    rcases ((st_mem_T s1 R X st e).1 he).2 with h | h
    · exact absurd h hT0
    · exact h.1
  · intro x hx
    rw [hclock, hpay]
    by_cases hxR : x ∈ R
    · by_cases hxX : x ∈ X
      · rw [hstX x hxX] at hx
        rcases hx with hx | hx
        · exact absurd hx hst_nb.1
        · exact absurd hx hst_nb.2
      · rcases hRst x hxR with h | ⟨h, -⟩
        · exact hI.level x (Or.inr h)
        · exact absurd h hxX
    · rw [hstout x hxR] at hx
      exact hI.level x hx
  · intro x hx
    exact ((st_mem_root s1 R X st x).1 hx).2
  · intro x hx
    have hxR : x ∉ R := by
      intro hxR
      by_cases hxX : x ∈ X
      · rw [hstX x hxX] at hx; exact hst_nb.2 hx
      · rw [hstRX x hxR hxX] at hx; exact absurd hx (by decide)
    have hxa : s.status x = .active := by rw [← hstout x hxR]; exact hx
    obtain ⟨σ, r, hr, hroot', ⟨y0, hy0, hy0s, hy0p⟩, hstrict, hreach⟩ := hI.active x hxa
    have hcompR : ∀ y ∈ s.comp x, y ∉ R := by
      intro y hy hyR
      apply hxR
      rw [hR] at hyR ⊢
      exact SimpleGraph.Reachable.trans hyR (FCI9.reach_mono hT1 hy).symm
    have hcompSt : ∀ y ∈ s.comp x, (settleState a s1 R X st).status y = .active := by
      intro y hy
      rw [hstout y (hcompR y hy), hI.status_comp hy, hxa]
    have hkeep : ∀ e ∈ s.T, Sum.inl e.1 ∈ s.comp x → e ∈ (settleState a s1 R X st).T := by
      intro e he hl
      refine (st_mem_T s1 R X st e).2 ⟨hT1 he, ?_⟩
      by_cases h0 : e ∈ tightCore a
      · exact Or.inl h0
      · right
        refine ⟨?_, ?_⟩
        · rw [hcompSt _ hl]; decide
        · rw [hcompSt _ ((st_comp_closed s.T x e he).1 hl)]; decide
    have hcomp : (settleState a s1 R X st).comp x = s.comp x := by
      ext y
      constructor
      · intro hy
        have hS : ∀ e ∈ (settleState a s1 R X st).T,
            (Sum.inl e.1 ∈ s.comp x ↔ Sum.inr e.2 ∈ s.comp x) := by
          intro e he
          have he1 := hTsub e he
          constructor
          · intro hl
            have heT : e ∈ s.T := hout_sT e he1 (hcompR _ hl)
            exact SimpleGraph.Reachable.trans hl (FCI9.reach_of_mem heT)
          · intro hr'
            have hlR : Sum.inl e.1 ∉ R := fun h => hcompR _ hr' ((hRcl e he1).1 h)
            have heT : e ∈ s.T := hout_sT e he1 hlR
            exact SimpleGraph.Reachable.trans hr' (FCI9.reach_of_mem heT).symm
        exact (FCI9.closed_reach (s.comp x) hS hy).1 (mem_comp_self' _ x)
      · intro hy
        exact FCI9.reach_restrict (s.comp x) (st_comp_closed s.T x) hkeep
          (mem_comp_self' _ x) hy
    have hkeep' : ∀ e ∈ s.T, Sum.inl e.1 ∈ compOf s.T r → e ∈ (settleState a s1 R X st).T := by
      intro e he hl
      have : compOf s.T r = s.comp x := comp_eq_of_mem hr
      rw [this] at hl
      exact hkeep e he hl
    refine ⟨σ, r, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcomp]; exact hr
    · rw [hcomp, ← hroot']
      ext y
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := ((st_mem_root s1 R X st y).1 h2).1
        rw [hr1] at this; exact this
      · rintro ⟨h1, h2⟩
        refine ⟨h1, (st_mem_root s1 R X st y).2 ⟨by rw [hr1]; exact h2, hcompSt y h1⟩⟩
    · exact ⟨y0, hy0, hy0s, by rw [hpay, hclock]; exact hy0p⟩
    · intro y hy hyr hys
      rw [hcomp] at hy
      rw [hclock, hpay]
      apply hstrict y hy _ hys
      intro hyr'
      exact hyr ((st_mem_root s1 R X st y).2 ⟨by rw [hr1]; exact hyr', hcompSt y hy⟩)
    · intro y hy
      rw [hcomp] at hy
      exact oreach_transfer hI.t0 hkeep' (hreach y hy)
  · obtain ⟨τ, ρ, hC, hJ⟩ := hI.cert
    let New : U ⊕ V → Prop := fun y => y ∈ X ∧ s.status y = .active
    obtain ⟨τ', hτ'⟩ : ∃ τ' : U ⊕ V → ℝ, ∀ y, τ' y = if New y then s.clock else τ y :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨ρ', hρ'⟩ : ∃ ρ' : U ⊕ V → ℕ, ∀ y,
        ρ' y = if New y then Finset.univ.sup ρ + 1 else ρ y := ⟨_, fun _ => rfl⟩
    have hτN : ∀ y, New y → τ' y = s.clock := fun y h => by rw [hτ', if_pos h]
    have hτO : ∀ y, ¬ New y → τ' y = τ y := fun y h => by rw [hτ', if_neg h]
    have hρN : ∀ y, New y → ρ' y = Finset.univ.sup ρ + 1 := fun y h => by rw [hρ', if_pos h]
    have hρO : ∀ y, ¬ New y → ρ' y = ρ y := fun y h => by rw [hρ', if_neg h]
    have hsetX : ∀ y ∈ X, Settled (settleState a s1 R X st) y := by
      intro y hy
      unfold Settled; rw [hstX y hy]
      rcases hst with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hset1 : ∀ y, Settled s y → Settled (settleState a s1 R X st) y ∧ ¬ New y := by
      intro y hy
      have hna : s.status y ≠ .active := by
        rcases hy with h | h <;> rw [h] <;> decide
      refine ⟨?_, fun h => hna h.2⟩
      by_cases hyR : y ∈ R
      · rcases hRst y hyR with h | ⟨hyX, -⟩
        · exact absurd h hna
        · exact hsetX y hyX
      · unfold Settled; rw [hstout y hyR]; exact hy
    have hset2 : ∀ y, Settled (settleState a s1 R X st) y → Settled s y ∨ New y := by
      intro y hy
      by_cases hyX : y ∈ X
      · by_cases hya : s.status y = .active
        · exact Or.inr ⟨hyX, hya⟩
        · left
          rcases hRst y (hXR hyX) with h | ⟨-, h⟩
          · exact absurd h hya
          · unfold Settled; rw [h]; exact hst
      · by_cases hyR : y ∈ R
        · unfold Settled at hy
          rw [hstRX y hyR hyX] at hy
          rcases hy with h | h <;> exact absurd h (by decide)
        · left
          unfold Settled at hy ⊢
          rwa [hstout y hyR] at hy
    refine ⟨τ', ρ', ?_, ?_⟩
    · intro x hx
      by_cases hn : New x
      · refine ⟨by rw [hτN x hn, hclock], ?_⟩
        intro q hq hqx
        rw [hpay] at hqx ⊢
        refine ⟨by rw [hτN x hn]; exact hI.level x (Or.inr hn.2), ?_⟩
        obtain ⟨y, hy⟩ := hcert x hn.1 hn.2 q hq hqx
        rcases hy with ⟨hys, hyq⟩ | ⟨hyX, -, hyp, hyneg⟩
        · obtain ⟨hys', hyn⟩ := hset1 y hys
          refine ⟨y, hys', Or.inr ⟨hyq, ?_⟩⟩
          rw [hτO y hyn, hτN x hn, hρO y hyn, hρN x hn]
          rcases ((hC y hys).1).lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr ⟨st_sgn_inj h,
              Nat.lt_succ_of_le (Finset.le_sup (f := ρ) (Finset.mem_univ y))⟩
        · exact ⟨y, hsetX y hyX, Or.inl ⟨by rw [hτN x hn]; exact hyp, hyneg⟩⟩
      · have hxs : Settled s x := (hset2 x hx).resolve_right hn
        obtain ⟨h1, h2⟩ := hC x hxs
        rw [hτO x hn]
        refine ⟨by rw [hclock]; exact h1, ?_⟩
        intro q hq hqx
        rw [hpay] at hqx ⊢
        obtain ⟨h3, y, hys, hy⟩ := h2 q hq hqx
        obtain ⟨hys', hyn⟩ := hset1 y hys
        refine ⟨h3, y, hys', ?_⟩
        rw [hτO y hyn, hρO y hyn, hρO x hn]
        exact hy
    · intro x hx hfx
      by_cases hn : New x
      · obtain ⟨y0, hy0X, hy0a, hy0p⟩ := hroot
        exact ⟨y0, hsetX y0 hy0X, hI.fund_of_ne (by rw [hy0a]; decide),
          by rw [hpay, hτN x hn]; exact hy0p⟩
      · obtain ⟨y, hys, hfy, hyp⟩ := hJ x ((hset2 x hx).resolve_right hn) hfx
        exact ⟨y, (hset1 y hys).1, hfy, by rw [hpay, hτO x hn]; exact hyp⟩
  · intro hd
    rw [hclock]
    exact hI.clock0 hd
end FCV2
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations
set_option linter.unusedSectionVars false
namespace FCV2
variable {U V : Type*} [Fintype U] [Fintype V]
lemma cs_rtg_restrict {α : Type*} {R1 R2 : α → α → Prop} (S : Set α) {r y : α}
    (h : Relation.ReflTransGen R1 r y) (hR : ∀ u w, R1 u w → R2 u w)
    (hS : ∀ v, Relation.ReflTransGen R1 r v → Relation.ReflTransGen R1 v y → v ∈ S) :
    Relation.ReflTransGen (fun u w => R2 u w ∧ u ∈ S ∧ w ∈ S) r y := by
  revert hS
  induction h with
  | refl => intro _; exact .refl
  | tail hrb hbc ih =>
    intro hS
    exact .tail (ih fun v h1 h2 => hS v h1 (h2.tail hbc))
      ⟨hR _ _ hbc, hS _ hrb (.single hbc), hS _ (hrb.tail hbc) .refl⟩
lemma cs_rtg_symm {α : Type*} {G : SimpleGraph α} {S : Set α} {u w : α}
    (h : Relation.ReflTransGen (fun u w => G.Adj u w ∧ u ∈ S ∧ w ∈ S) u w) :
    Relation.ReflTransGen (fun u w => G.Adj u w ∧ u ∈ S ∧ w ∈ S) w u := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head ⟨hbc.1.symm, hbc.2.2, hbc.2.1⟩ ih
lemma cs_rtg_mono {α : Type*} {G : SimpleGraph α} {S S' : Set α} (hS : S ⊆ S') {u w : α}
    (h : Relation.ReflTransGen (fun u w => G.Adj u w ∧ u ∈ S ∧ w ∈ S) u w) :
    Relation.ReflTransGen (fun u w => G.Adj u w ∧ u ∈ S' ∧ w ∈ S') u w := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1, hS hbc.2.1, hS hbc.2.2⟩
lemma cs_joins_adj {T : Finset (U × V)} {e : U × V} (he : e ∈ T) {u w : U ⊕ V}
    (hj : Joins e u w) : (graphOf T).Adj u w := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact FCI9.adj_of_mem he
  · exact (FCI9.adj_of_mem he).symm
lemma cs_adj_mono {T T' : Finset (U × V)} (hT : T ⊆ T') {u w : U ⊕ V}
    (h : (graphOf T).Adj u w) : (graphOf T').Adj u w := by
  obtain ⟨e, he, hj⟩ := FCI9.adj_graphOf h
  exact cs_joins_adj (hT he) hj
lemma cs_ostep_adj {d : Dir} {a : U → V → ℝ} {s : AlgState U V} {σ : Side}
    {T : Finset (U × V)} (hT0 : tightCore a ⊆ T) (hT : s.T ⊆ T) {u w : U ⊕ V}
    (h : OStep d a s σ u w) : (graphOf T).Adj u w := by
  rcases h with ⟨e, he, hj⟩ | ⟨e, he, hj, -⟩
  · exact cs_joins_adj (hT0 he) hj
  · exact cs_joins_adj (hT he) hj
lemma cs_joins_symm {e : U × V} {u w : U ⊕ V} (h : Joins e u w) : Joins e w u := by
  unfold Joins at *; tauto
lemma cs_joins_side {e : U × V} {u w : U ⊕ V} (h : Joins e u w) : sideOf w = (sideOf u).opp := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
lemma cs_dec_opp {d : Dir} {σ σ' : Side}
    (h : decreasingSide d σ' = (decreasingSide d σ).opp) : σ' = σ.opp := by
  cases d <;> cases σ <;> cases σ' <;> simp_all [decreasingSide, Side.opp]
lemma cs_opp_ne (σ : Side) {t : Side} (h : t = σ.opp) : t ≠ σ := by
  subst h; cases σ <;> decide
lemma cs_opp_opp (σ : Side) : σ.opp.opp = σ := by cases σ <;> rfl
lemma cs_sgn_ne (d : Dir) : d.sgn ≠ 0 := by cases d <;> norm_num [Dir.sgn]
lemma cs_gval_ne {d : Dir} {σ : Side} {p q : Payoff U V} {x : U ⊕ V}
    (h : profit q x ≠ profit p x) : gval d σ p q x ≠ 0 := by
  unfold gval
  have h1 : (if sideOf x = σ then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  exact mul_ne_zero h1 (mul_ne_zero (cs_sgn_ne d) (sub_ne_zero.2 h))
lemma cs_gval_zero {d : Dir} {σ : Side} {p q : Payoff U V} {x : U ⊕ V}
    (h : profit q x = profit p x) : gval d σ p q x = 0 := by
  unfold gval; rw [h, sub_self, mul_zero, mul_zero]
lemma cs_ext_unique {d : Dir} {a : U → V → ℝ} {p : Payoff U V} {C : Set (U ⊕ V)} {m m' : ℝ}
    (h : IsExtremeValue d a p C m) (h' : IsExtremeValue d a p C m') : m = m' := by
  obtain ⟨⟨x, hx, hxe, rfl⟩, h1⟩ := h
  obtain ⟨⟨x', hx', hxe', rfl⟩, h2⟩ := h'
  have e1 := h1 x' hx' hxe'
  have e2 := h2 x hx hxe
  cases d <;> simp only [Dir.sgn, one_mul, neg_mul, neg_le_neg_iff] at e1 e2 <;> linarith
def cs_Apart (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (σ : Side) (r : U ⊕ V)
    (W : Set (U ⊕ V)) : Set (U ⊕ V) :=
  {y | OReach d a s σ r y ∧ ∃ w ∈ W, OReach d a s σ y w}
section apart
variable {d : Dir} {a : U → V → ℝ} {s : AlgState U V} {σ : Side} {r : U ⊕ V} {W : Set (U ⊕ V)}
lemma cs_Apart_cl {y : U ⊕ V} (hy : y ∈ cs_Apart d a s σ r W) :
    h0Component a y ⊆ cs_Apart d a s σ r W := by
  intro y' hy'
  refine ⟨hy.1.trans (oreach_of_h0 hy'), ?_⟩
  obtain ⟨w, hw, hyw⟩ := hy.2
  refine ⟨w, hw, (oreach_of_h0 ?_).trans hyw⟩
  rw [h0_eq_of_mem hy']; exact mem_h0_self y
lemma cs_Apart_sub (hT : tightCore a ⊆ s.T) : cs_Apart d a s σ r W ⊆ s.comp r :=
  fun _ hy => oreach_mem_comp hT hy.1
lemma cs_Apart_walk {T : Finset (U × V)} (hT0 : tightCore a ⊆ T) (hT : s.T ⊆ T)
    {S : Set (U ⊕ V)} (hS : cs_Apart d a s σ r W ⊆ S) {y : U ⊕ V}
    (hy : y ∈ cs_Apart d a s σ r W) :
    Relation.ReflTransGen (fun u w => (graphOf T).Adj u w ∧ u ∈ S ∧ w ∈ S) r y := by
  obtain ⟨w, hw, hyw⟩ := hy.2
  exact cs_rtg_restrict S hy.1 (fun u v h => cs_ostep_adj hT0 hT h)
    (fun v h1 h2 => hS ⟨h1, w, hw, h2.trans hyw⟩)
lemma cs_Apart_mem {w : U ⊕ V} (hw : w ∈ W) (h : OReach d a s σ r w) :
    w ∈ cs_Apart d a s σ r W := ⟨h, w, hw, .refl⟩
lemma cs_Apart_root {w : U ⊕ V} (hw : w ∈ W) (h : OReach d a s σ r w) :
    r ∈ cs_Apart d a s σ r W := ⟨.refl, w, hw, h⟩
end apart
section inv
variable {d : Dir} {a : U → V → ℝ} {s : AlgState U V}
lemma cs_status_active (hI : Inv d a s) {x y : U ⊕ V} (hx : s.status x = .active)
    (hy : y ∈ s.comp x) : s.status y = .active := by
  rw [hI.status_comp hy, hx]
lemma cs_h0_sub (hI : Inv d a s) {x r : U ⊕ V} (hr : r ∈ s.comp x) :
    h0Component a r ⊆ s.comp x := by
  have := h0_sub_comp hI.t0 r
  rwa [show compOf s.T r = s.comp x from comp_eq_of_mem hr] at this
lemma cs_essential_active (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) {y : U ⊕ V}
    (hy : s.status y = .active) : IsEssential a y :=
  essential_of_fund ha (hI.fund_of_ne (by rw [hy]; decide))
lemma cs_root_neg (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) {x : U ⊕ V} {σ : Side}
    {r : U ⊕ V} (hA : ActiveOKσ d a s x σ r) {q : Payoff U V} (hq : q ∈ core a)
    (hneg : gval d σ s.pay q r < 0) :
    ∃ y ∈ h0Component a r, profit s.pay y = s.clock ∧
      d.sgn * (profit q y - profit s.pay y) < 0 := by
  obtain ⟨y, hy, hys, hyp⟩ := hA.2.2.1
  refine ⟨y, hy, hyp, ?_⟩
  rw [← gval_of_side (d := d) (p := s.pay) (q := q) hys,
    ← gval_h0 (d := d) (σ := σ) ha hI.core hq hy]
  exact hneg
lemma cs_C0_extreme (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) {x : U ⊕ V}
    (hx : s.status x = .active) {σ : Side} {r : U ⊕ V} (hA : ActiveOKσ d a s x σ r) :
    IsExtremeValue d a s.pay (s.comp x ∩ s.root) s.clock ∧
      ExtremeOn d a s.pay (s.comp x ∩ s.root) σ := by
  obtain ⟨hr, hroot, ⟨y, hy, hys, hyp⟩, -, -⟩ := hA
  have hyD : y ∈ s.comp x := cs_h0_sub hI hr hy
  have hye := cs_essential_active ha hI (cs_status_active hI hx hyD)
  have hyC : y ∈ s.comp x ∩ s.root := by rw [hroot]; exact hy
  have hext : IsExtremeValue d a s.pay (s.comp x ∩ s.root) s.clock :=
    ⟨⟨y, hyC, hye, hyp⟩, fun z hz _ => hI.level z (Or.inr (cs_status_active hI hx hz.1))⟩
  exact ⟨hext, s.clock, hext, y, hyC, hys, hye, hyp⟩
end inv
theorem inv_finishRepaired {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    {s : AlgState U V} (hI : Inv d a s) {x : U ⊕ V} (hx : s.status x = .active)
    (hf : IsFullyRepaired d a s.pay (s.comp x)) : Inv d a (finishRepaired d a s x) := by
  classical
  obtain ⟨σ, r, hA⟩ := hI.active x hx
  have hA0 := hA
  obtain ⟨hr, hroot, ⟨y0, hy0, hy0s, hy0p⟩, hstrict, hreach⟩ := hA0
  have hext := hI.active_extreme ha hx hA
  have hC0 := cs_C0_extreme ha hI hx hA
  set W : Set (U ⊕ V) := {w | w ∈ s.comp x ∧ IsEssential a w ∧ sideOf w = σ.opp ∧
    profit s.pay w = s.clock} with hWdef
  have hWne : ∃ w, w ∈ W := by
    have hopp : ExtremeOn d a s.pay (s.comp x) σ.opp := by
      cases σ
      · exact hf.2
      · exact hf.1
    obtain ⟨m, hm, w, hwD, hws, hwe, hwm⟩ := hopp
    exact ⟨w, hwD, hwe, hws, by rw [hwm]; exact cs_ext_unique hm hext.1⟩
  obtain ⟨w0, hw0⟩ := hWne
  set A := cs_Apart d a s σ r W with hAdef
  set req : Set (U ⊕ V) := (s.comp x ∩ s.root) ∪
    {x' | ∃ y ∈ s.comp x, x' ∈ h0Component a y ∧ IsEssential a y ∧
      (∃ m, IsExtremeValue d a s.pay (s.comp x ∩ s.root) m ∧ profit s.pay y = m) ∧
      ∃ σ', ExtremeOn d a s.pay (s.comp x ∩ s.root) σ' ∧ sideOf y = σ'.opp} with hreqdef
  have hrA : r ∈ A := cs_Apart_root hw0 (hreach w0 hw0.1)
  have hC0A : h0Component a r ⊆ A := cs_Apart_cl hrA
  have hWA : W ⊆ A := fun w hw => cs_Apart_mem hw (hreach w hw.1)
  have hreqA : req ⊆ A := by
    rintro x' (hx' | ⟨y, hyD, hx'y, hye, ⟨m, hm, hym⟩, σ', hσ', hys⟩)
    · rw [hroot] at hx'; exact hC0A hx'
    · have hm' : m = s.clock := cs_ext_unique hm hC0.1
      rcases (show σ' = σ ∨ σ' = σ.opp by cases σ <;> cases σ' <;> simp [Side.opp]) with h | h
      · subst h
        exact cs_Apart_cl (hWA ⟨hyD, hye, hys, hym.trans hm'⟩) hx'y
      · subst h
        rw [cs_opp_opp] at hys
        have hyroot : y ∈ s.root := by
          by_contra hn
          have := hstrict y hyD hn hys
          rw [hym, hm'] at this; exact lt_irrefl _ this
        have hyC0 : y ∈ h0Component a r := by rw [← hroot]; exact ⟨hyD, hyroot⟩
        rw [h0_eq_of_mem hyC0] at hx'y
        exact hC0A hx'y
  have hAR : A ⊆ s.comp x := by
    have := cs_Apart_sub (d := d) (σ := σ) (r := r) (W := W) hI.t0
    rwa [show s.comp r = s.comp x from comp_eq_of_mem hr] at this
  have hcl : ∀ y ∈ A, h0Component a y ⊆ A := fun y hy => cs_Apart_cl hy
  have hconn : ((graphOf s.T).induce A).Connected :=
    induce_connected_of_reach hrA fun y hy => cs_Apart_walk hI.t0 subset_rfl subset_rfl hy
  have hX := minSubtree_props hreqA hAR hcl hconn
  have hXA := minSubtree_subset (T := s.T) (R := s.comp x) hreqA hAR hcl hconn
  have hy0X : y0 ∈ minSubtree a s.T (s.comp x) req := by
    apply hX.1; left; rw [hroot]; exact hy0
  have hy0D : y0 ∈ s.comp x := cs_h0_sub hI hr hy0
  show Inv d a (settleState a s (s.comp x) (minSubtree a s.T (s.comp x) req) .fullyRepaired)
  refine inv_settle ha hI rfl rfl rfl rfl subset_rfl (fun e he hn => absurd he hn) (Or.inr rfl)
    x hx rfl (fun y hy => Or.inl (cs_status_active hI hx hy)) hX.2.1 hX.2.2 ?_
    ⟨y0, hy0X, cs_status_active hI hx hy0D, hy0p⟩
  intro x' hx'X _ q hq hqx
  obtain ⟨hrx', w, hwW, hx'w⟩ := hXA hx'X
  have hne := cs_gval_ne (d := d) (σ := σ) hqx
  have hmono1 := gval_mono (q := q) ha hI.tight hI.core hq hrx'
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨y, hy, hyp, hyn⟩ := cs_root_neg ha hI hA hq (lt_of_le_of_lt hmono1 hneg)
    refine ⟨y, Or.inr ⟨hX.1 (Or.inl (by rw [hroot]; exact hy)),
      cs_status_active hI hx (cs_h0_sub hI hr hy), hyp, hyn⟩⟩
  · have hmono2 := gval_mono (q := q) ha hI.tight hI.core hq hx'w
    obtain ⟨hwD, hwe, hws, hwp⟩ := hwW
    refine ⟨w, Or.inr ⟨hX.1 (Or.inr ⟨w, hwD, mem_h0_self w, hwe, ⟨s.clock, hC0.1, hwp⟩,
      σ, hC0.2, hws⟩), cs_status_active hI hx hwD, hwp, ?_⟩⟩
    have := gval_of_not_side (d := d) (σ := σ) (p := s.pay) (q := q) (cs_opp_ne σ hws)
    linarith
open Classical in
lemma cs_pe_active {a : U → V → ℝ} {s : AlgState U V} {e : U × V} {z z' : U ⊕ V}
    (h : s.status z' = .active) :
    processEdge a s e z z' = settleState a { s with T := insert e s.T }
      (compOf (insert e s.T) z)
      (minSubtree a (insert e s.T) (compOf (insert e s.T) z)
        (s.comp z ∩ s.root ∪ h0Component a z ∪ (s.comp z' ∩ s.root) ∪ h0Component a z'))
      .fullyRepaired := by
  unfold processEdge settleState; rw [h]
open Classical in
lemma cs_pe_settled {a : U → V → ℝ} {s : AlgState U V} {e : U × V} {z z' : U ⊕ V}
    (h : s.status z' = .frozen ∨ s.status z' = .fullyRepaired) :
    processEdge a s e z z' = settleState a { s with T := insert e s.T }
      (compOf (insert e s.T) z)
      (minSubtree a (insert e s.T) (compOf (insert e s.T) z)
        (s.comp z' ∪ (s.comp z ∩ s.root) ∪ h0Component a z))
      (s.status z') := by
  rcases h with h | h <;> (unfold processEdge settleState; rw [h])
theorem inv_processEdge_settle {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    {s : AlgState U V} (hI : Inv d a s) {e : U × V} {z z' : U ⊕ V}
    (hl : IsLegitimate_v2 d a s e z z') (hz' : s.status z' ≠ .bin) :
    Inv d a (processEdge a s e z z') := by
  classical
  obtain ⟨⟨hj, -, -, -, hfair, hza, -, -, σ1, hσ1, hzs⟩, hv2⟩ := hl
  have hj : Joins e z z' := hj
  obtain ⟨σ, r, hA⟩ := hI.active z hza
  have hA0 := hA
  obtain ⟨hr, hroot, ⟨y0, hy0, hy0s, hy0p⟩, -, hreach⟩ := hA0
  rw [hI.orient ha hza hA hσ1] at hzs
  set T' := insert e s.T with hT'def
  have hTT' : s.T ⊆ T' := Finset.subset_insert _ _
  have hT0' : tightCore a ⊆ T' := hI.t0.trans hTT'
  have he' : e ∈ T' := Finset.mem_insert_self _ _
  have hz'R : z' ∈ compOf T' z := joins_mem_comp he' hj
  have hRcases : ∀ y ∈ compOf T' z, y ∈ s.comp z ∨ y ∈ s.comp z' := fun y hy =>
    FCI9.reach_insert hj hy
  have hzR : s.comp z ⊆ compOf T' z := fun y hy => FCI9.reach_mono hTT' hy
  have hz'Rs : s.comp z' ⊆ compOf T' z := fun y hy =>
    SimpleGraph.Reachable.trans hz'R (FCI9.reach_mono hTT' hy)
  have hT1' : ∀ f ∈ ({ s with T := insert e s.T } : AlgState U V).T, f ∉ s.T →
      IsFairlyPaid a s.pay f ∧ Sum.inl f.1 ∈ compOf T' z ∧ Sum.inr f.2 ∈ compOf T' z := by
    intro f hf hn
    have hfe : f = e := by
      rcases Finset.mem_insert.1 hf with h | h
      · exact h
      · exact absurd h hn
    subst hfe
    refine ⟨hfair, ?_⟩
    have h1 : z ∈ compOf T' z := mem_comp_self' _ _
    rcases hj with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [← h2, ← h3]; exact ⟨h1, hz'R⟩
    · rw [← h2, ← h3]; exact ⟨hz'R, h1⟩
  have hrAz : cs_Apart d a s σ r {z} ⊆ compOf T' z := by
    intro y hy
    apply hzR
    have := cs_Apart_sub (d := d) (σ := σ) (r := r) (W := {z}) hI.t0 hy
    rwa [show s.comp r = s.comp z from comp_eq_of_mem hr] at this
  have hzApart : z ∈ cs_Apart d a s σ r {z} :=
    cs_Apart_mem rfl (hreach z (mem_comp_self' _ _))
  have hrApart : r ∈ cs_Apart d a s σ r {z} :=
    cs_Apart_root rfl (hreach z (mem_comp_self' _ _))
  have hy0D : y0 ∈ s.comp z := cs_h0_sub hI hr hy0
  rcases hstz : s.status z' with _ | _ | _ | _
  · exact absurd hstz hz'
  ·
    rw [cs_pe_active hstz]
    obtain ⟨σ2, hσ2, hz's⟩ := hv2 hstz
    obtain ⟨σ', r', hA'⟩ := hI.active z' hstz
    have hA0' := hA'
    obtain ⟨hr', hroot', ⟨y0', hy0', hy0s', hy0p'⟩, -, hreach'⟩ := hA0'
    rw [hI.orient ha hstz hA' hσ2] at hz's
    have hσ' : σ' = σ.opp := by
      apply cs_dec_opp; rw [← hz's, ← hzs]; exact cs_joins_side hj
    have hσo : σ'.opp = σ := by rw [hσ', cs_opp_opp]
    set A1 := cs_Apart d a s σ r {z}
    set A2 := cs_Apart d a s σ' r' {z'}
    set req := s.comp z ∩ s.root ∪ h0Component a z ∪ (s.comp z' ∩ s.root) ∪ h0Component a z'
    have hz'A2 : z' ∈ A2 := cs_Apart_mem rfl (hreach' z' (mem_comp_self' _ _))
    have hr'A2 : r' ∈ A2 := cs_Apart_root rfl (hreach' z' (mem_comp_self' _ _))
    have hreqA : req ⊆ A1 ∪ A2 := by
      rintro y (((hy | hy) | hy) | hy)
      · rw [hroot] at hy; exact Or.inl (cs_Apart_cl hrApart hy)
      · exact Or.inl (cs_Apart_cl hzApart hy)
      · rw [hroot'] at hy; exact Or.inr (cs_Apart_cl hr'A2 hy)
      · exact Or.inr (cs_Apart_cl hz'A2 hy)
    have hAR : A1 ∪ A2 ⊆ compOf T' z := by
      rintro y (hy | hy)
      · exact hrAz hy
      · apply hz'Rs
        have := cs_Apart_sub (d := d) (σ := σ') (r := r') (W := {z'}) hI.t0 hy
        rwa [show s.comp r' = s.comp z' from comp_eq_of_mem hr'] at this
    have hcl : ∀ y ∈ A1 ∪ A2, h0Component a y ⊆ A1 ∪ A2 := by
      rintro y (hy | hy)
      · exact (cs_Apart_cl hy).trans Set.subset_union_left
      · exact (cs_Apart_cl hy).trans Set.subset_union_right
    have hconn : ((graphOf T').induce (A1 ∪ A2)).Connected := by
      refine induce_connected_of_reach (Or.inl hrApart) ?_
      rintro y (hy | hy)
      · exact cs_Apart_walk hT0' hTT' Set.subset_union_left hy
      · have w1 := cs_Apart_walk (S := A1 ∪ A2) hT0' hTT' Set.subset_union_left hzApart
        have w2 := cs_rtg_symm
          (cs_Apart_walk (S := A1 ∪ A2) hT0' hTT' Set.subset_union_right hz'A2)
        have w3 := cs_Apart_walk (S := A1 ∪ A2) hT0' hTT' Set.subset_union_right hy
        exact (w1.tail ⟨cs_joins_adj he' hj, Or.inl hzApart, Or.inr hz'A2⟩).trans (w2.trans w3)
    have hX := minSubtree_props hreqA hAR hcl hconn
    have hXA := minSubtree_subset (T := T') (R := compOf T' z) hreqA hAR hcl hconn
    have hroot0 : ∀ y ∈ h0Component a r, y ∈ minSubtree a T' (compOf T' z) req := by
      intro y hy; apply hX.1; left; left; left; rw [hroot]; exact hy
    have hroot0' : ∀ y ∈ h0Component a r', y ∈ minSubtree a T' (compOf T' z) req := by
      intro y hy; apply hX.1; left; right; rw [hroot']; exact hy
    refine inv_settle (s1 := { s with T := insert e s.T }) ha hI rfl rfl rfl rfl hTT' hT1' (Or.inr rfl) z hza rfl ?_ hX.2.1 hX.2.2
      ?_ ⟨y0, hroot0 y0 hy0, cs_status_active hI hza hy0D, hy0p⟩
    · intro y hy
      rcases hRcases y hy with h | h
      · exact Or.inl (cs_status_active hI hza h)
      · exact Or.inl (cs_status_active hI hstz h)
    · intro x' hx'X _ q hq hqx
      have hop : ∀ v, gval d σ' s.pay q v = - gval d σ s.pay q v := by
        intro v; rw [hσ']; exact gval_opp _ _ _
      have hhop := gval_hop (σ := σ) hq hfair hj hzs
      have hhop' := gval_hop (σ := σ') hq hfair (cs_joins_symm hj) hz's
      have hm1 := gval_mono (σ := σ) (q := q) ha hI.tight hI.core hq (hreach z (mem_comp_self' _ _))
      have hm2 := gval_mono (σ := σ') (q := q) ha hI.tight hI.core hq
        (hreach' z' (mem_comp_self' _ _))
      have key : ∀ v, profit q v ≠ profit s.pay v →
          gval d σ s.pay q r ≤ gval d σ s.pay q v → gval d σ s.pay q v ≤ gval d σ s.pay q r' →
          ∃ y, (Settled s y ∧ profit q y ≠ profit s.pay y) ∨
            (y ∈ minSubtree a T' (compOf T' z) req ∧ s.status y = .active ∧
              profit s.pay y = s.clock ∧ d.sgn * (profit q y - profit s.pay y) < 0) := by
        intro v hv h1 h2
        rcases lt_or_gt_of_ne (cs_gval_ne (d := d) (σ := σ) hv) with hneg | hpos
        · obtain ⟨y, hy, hyp, hyn⟩ := cs_root_neg ha hI hA hq (lt_of_le_of_lt h1 hneg)
          exact ⟨y, Or.inr ⟨hroot0 y hy, cs_status_active hI hza (cs_h0_sub hI hr hy), hyp, hyn⟩⟩
        · have : gval d σ' s.pay q r' < 0 := by rw [hop]; linarith
          obtain ⟨y, hy, hyp, hyn⟩ := cs_root_neg ha hI hA' hq this
          exact ⟨y, Or.inr ⟨hroot0' y hy, cs_status_active hI hstz (cs_h0_sub hI hr' hy),
            hyp, hyn⟩⟩
      rcases hXA hx'X with hx1 | hx2
      · obtain ⟨hrx, w, hw, hxw⟩ := hx1
        rw [Set.mem_singleton_iff.1 hw] at hxw
        have a1 := gval_mono (σ := σ) (q := q) ha hI.tight hI.core hq hrx
        have a2 := gval_mono (σ := σ) (q := q) ha hI.tight hI.core hq hxw
        rw [hop, hop] at hm2
        exact key x' hqx a1 (by linarith)
      · obtain ⟨hrx, w, hw, hxw⟩ := hx2
        rw [Set.mem_singleton_iff.1 hw] at hxw
        have a1 := gval_mono (σ := σ') (q := q) ha hI.tight hI.core hq hrx
        have a2 := gval_mono (σ := σ') (q := q) ha hI.tight hI.core hq hxw
        rw [hop, hop] at a1 a2 hhop' hm2
        exact key x' hqx (by linarith) (by linarith)
  all_goals
    have hset : s.status z' = .frozen ∨ s.status z' = .fullyRepaired := by
      rw [hstz]; first | exact Or.inl rfl | exact Or.inr rfl
    rw [cs_pe_settled hset]
    set A1 := cs_Apart d a s σ r {z}
    set req := s.comp z' ∪ (s.comp z ∩ s.root) ∪ h0Component a z
    have hreqA : req ⊆ s.comp z' ∪ A1 := by
      rintro y ((hy | hy) | hy)
      · exact Or.inl hy
      · rw [hroot] at hy; exact Or.inr (cs_Apart_cl hrApart hy)
      · exact Or.inr (cs_Apart_cl hzApart hy)
    have hAR : s.comp z' ∪ A1 ⊆ compOf T' z := by
      rintro y (hy | hy)
      · exact hz'Rs hy
      · exact hrAz hy
    have hcl : ∀ y ∈ s.comp z' ∪ A1, h0Component a y ⊆ s.comp z' ∪ A1 := by
      rintro y (hy | hy)
      · have := h0_sub_comp hI.t0 y
        rw [show compOf s.T y = s.comp z' from comp_eq_of_mem hy] at this
        exact this.trans Set.subset_union_left
      · exact (cs_Apart_cl hy).trans Set.subset_union_right
    have hconn : ((graphOf T').induce (s.comp z' ∪ A1)).Connected := by
      refine induce_connected_of_reach (Or.inr hrApart) ?_
      rintro y (hy | hy)
      · have w1 := cs_Apart_walk (S := s.comp z' ∪ A1) hT0' hTT' Set.subset_union_right hzApart
        have hz'z' : z' ∈ s.comp z' := mem_comp_self' _ _
        have w2 : Relation.ReflTransGen
            (fun u w => (graphOf T').Adj u w ∧ u ∈ s.comp z' ∪ A1 ∧ w ∈ s.comp z' ∪ A1) z' y := by
          have hrt := (SimpleGraph.reachable_iff_reflTransGen _ _).1 hy
          refine cs_rtg_restrict _ hrt (fun u w h => cs_adj_mono hTT' h) (fun v h1 _ => ?_)
          left
          exact (SimpleGraph.reachable_iff_reflTransGen _ _).2 h1
        exact (w1.tail ⟨cs_joins_adj he' hj, Or.inr hzApart, Or.inl hz'z'⟩).trans w2
      · exact cs_Apart_walk hT0' hTT' Set.subset_union_right hy
    have hX := minSubtree_props hreqA hAR hcl hconn
    have hXA := minSubtree_subset (T := T') (R := compOf T' z) hreqA hAR hcl hconn
    have hroot0 : ∀ y ∈ h0Component a r, y ∈ minSubtree a T' (compOf T' z) req := by
      intro y hy; apply hX.1; left; right; rw [hroot]; exact hy
    refine inv_settle (s1 := { s with T := insert e s.T }) ha hI rfl rfl rfl rfl hTT' hT1' hset z hza rfl ?_ hX.2.1 hX.2.2
      ?_ ⟨y0, hroot0 y0 hy0, cs_status_active hI hza hy0D, hy0p⟩
    · intro y hy
      rcases hRcases y hy with h | h
      · exact Or.inl (cs_status_active hI hza h)
      · exact Or.inr ⟨hX.1 (Or.inl (Or.inl h)), hI.status_comp h⟩
    · intro x' hx'X hx'a q hq hqx
      rcases hXA hx'X with hx1 | hx1
      · rw [hI.status_comp hx1, hstz] at hx'a; exact absurd hx'a (by decide)
      obtain ⟨hrx, w, hw, hxw⟩ := hx1
      rw [Set.mem_singleton_iff.1 hw] at hxw
      have a1 := gval_mono (σ := σ) (q := q) ha hI.tight hI.core hq hrx
      have a2 := gval_mono (σ := σ) (q := q) ha hI.tight hI.core hq hxw
      have hhop := gval_hop (σ := σ) hq hfair hj hzs
      rcases lt_or_gt_of_ne (cs_gval_ne (d := d) (σ := σ) hqx) with hneg | hpos
      · obtain ⟨y, hy, hyp, hyn⟩ := cs_root_neg ha hI hA hq (lt_of_le_of_lt a1 hneg)
        exact ⟨y, Or.inr ⟨hroot0 y hy, cs_status_active hI hza (cs_h0_sub hI hr hy), hyp, hyn⟩⟩
      · refine ⟨z', Or.inl ⟨?_, fun h => ?_⟩⟩
        · unfold Settled; rw [hstz]; first | exact Or.inl rfl | exact Or.inr rfl
        · have := cs_gval_zero (d := d) (σ := σ) h
          linarith
theorem inv_freezeAtFloor {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    {s : AlgState U V} (hI : Inv .down a s) {z : U ⊕ V} (hz : ZeroFloor a s z) :
    Inv .down a (freezeAtFloor a s z) := by
  classical
  obtain ⟨hza, hze, hrate, hp0⟩ := hz
  obtain ⟨σ, r, hA⟩ := hI.active z hza
  have hA0 := hA
  obtain ⟨hr, hroot, ⟨y0, hy0, hy0s, hy0p⟩, -, hreach⟩ := hA0
  have hEO : ExtremeOnlyOn .down a s.pay (s.comp z) (sideOf z) := by
    unfold rate at hrate
    rw [if_pos ⟨hza, hze⟩] at hrate
    split_ifs at hrate with h1 h2
    · exact h1
    · norm_num [Dir.sgn] at hrate
    · norm_num at hrate
  have hzs : sideOf z = σ := hI.orient ha hza hA hEO
  set A1 := cs_Apart .down a s σ r {z}
  set req := (s.comp z ∩ s.root) ∪ h0Component a z
  have hzApart : z ∈ A1 := cs_Apart_mem rfl (hreach z (mem_comp_self' _ _))
  have hrApart : r ∈ A1 := cs_Apart_root rfl (hreach z (mem_comp_self' _ _))
  have hreqA : req ⊆ A1 := by
    rintro y (hy | hy)
    · rw [hroot] at hy; exact cs_Apart_cl hrApart hy
    · exact cs_Apart_cl hzApart hy
  have hAR : A1 ⊆ s.comp z := by
    have := cs_Apart_sub (d := .down) (σ := σ) (r := r) (W := {z}) hI.t0
    rwa [show s.comp r = s.comp z from comp_eq_of_mem hr] at this
  have hcl : ∀ y ∈ A1, h0Component a y ⊆ A1 := fun y hy => cs_Apart_cl hy
  have hconn : ((graphOf s.T).induce A1).Connected :=
    induce_connected_of_reach hrApart fun y hy => cs_Apart_walk hI.t0 subset_rfl subset_rfl hy
  have hX := minSubtree_props hreqA hAR hcl hconn
  have hXA := minSubtree_subset (T := s.T) (R := s.comp z) hreqA hAR hcl hconn
  have hroot0 : ∀ y ∈ h0Component a r, y ∈ minSubtree a s.T (s.comp z) req := by
    intro y hy; apply hX.1; left; rw [hroot]; exact hy
  have hy0D : y0 ∈ s.comp z := cs_h0_sub hI hr hy0
  show Inv .down a (settleState a s (s.comp z) (minSubtree a s.T (s.comp z) req) .frozen)
  refine inv_settle ha hI rfl rfl rfl rfl subset_rfl (fun e he hn => absurd he hn) (Or.inl rfl)
    z hza rfl (fun y hy => Or.inl (cs_status_active hI hza hy)) hX.2.1 hX.2.2 ?_
    ⟨y0, hroot0 y0 hy0, cs_status_active hI hza hy0D, hy0p⟩
  intro x' hx'X _ q hq hqx
  obtain ⟨hrx, w, hw, hxw⟩ := hXA hx'X
  rw [Set.mem_singleton_iff.1 hw] at hxw
  have a1 := gval_mono (σ := σ) (q := q) ha hI.tight hI.core hq hrx
  have a2 := gval_mono (σ := σ) (q := q) ha hI.tight hI.core hq hxw
  have hgz : gval .down σ s.pay q z ≤ 0 := by
    rw [gval_of_side hzs]
    have := core_nonneg hq z
    simp only [Dir.sgn]; linarith
  rcases lt_or_gt_of_ne (cs_gval_ne (d := .down) (σ := σ) hqx) with hneg | hpos
  · obtain ⟨y, hy, hyp, hyn⟩ := cs_root_neg ha hI hA hq (lt_of_le_of_lt a1 hneg)
    exact ⟨y, Or.inr ⟨hroot0 y hy, cs_status_active hI hza (cs_h0_sub hI hr hy), hyp, hyn⟩⟩
  · linarith
end FCV2
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations
namespace FCV2
variable {U V : Type*} [Fintype U] [Fintype V]
lemma b1_st_in {s : AlgState U V} {X : Set (U ⊕ V)} {st : Status} {y : U ⊕ V} (h : y ∈ X) :
    (setStatus s X st).status y = st := by
  simp [setStatus, h]
lemma b1_st_out {s : AlgState U V} {X : Set (U ⊕ V)} {st : Status} {y : U ⊕ V} (h : y ∉ X) :
    (setStatus s X st).status y = s.status y := by
  simp [setStatus, h]
lemma b1_cleanup_T (a : U → V → ℝ) (s : AlgState U V) (e : U × V) :
    e ∈ (cleanup a s).T ↔ e ∈ s.T ∧ (e ∈ tightCore a ∨
      (s.status (Sum.inl e.1) ≠ .bin ∧ s.status (Sum.inr e.2) ≠ .bin)) := by
  simp [cleanup]
lemma b1_cleanup_root (a : U → V → ℝ) (s : AlgState U V) (x : U ⊕ V) :
    x ∈ (cleanup a s).root ↔ x ∈ s.root ∧ s.status x = .active := by
  simp [cleanup]
lemma b1_edge_comp {T : Finset (U × V)} {e : U × V} (he : e ∈ T) (w : U ⊕ V) :
    Sum.inl e.1 ∈ compOf T w ↔ Sum.inr e.2 ∈ compOf T w := by
  show (graphOf T).Reachable w _ ↔ (graphOf T).Reachable w _
  exact ⟨fun h => h.trans (FCI9.reach_of_mem he), fun h => h.trans (FCI9.reach_of_mem he).symm⟩
lemma b1_cert_congr {d : Dir} {a : U → V → ℝ} {s s' : AlgState U V} (hp : s'.pay = s.pay)
    (hc : s'.clock = s.clock) (hS : ∀ w, Settled s' w ↔ Settled s w)
    (h : ∃ τ ρ, Cert d a s τ ρ ∧
      ∀ x, Settled s x → Fund a x → ∃ y, Settled s y ∧ Fund a y ∧ profit s.pay y = τ x) :
    ∃ τ ρ, Cert d a s' τ ρ ∧
      ∀ x, Settled s' x → Fund a x → ∃ y, Settled s' y ∧ Fund a y ∧ profit s'.pay y = τ x := by
  unfold Cert at h ⊢
  simp only [hp, hc, hS]
  exact h
lemma b1_sgn_eq {d : Dir} {x y : ℝ} (h : d.sgn * x = d.sgn * y) : x = y := by
  cases d <;> simp [Dir.sgn] at h <;> linarith
theorem inv_activate {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    {s : AlgState U V} (hI : Inv d a s) {x : U ⊕ V} (hx : s.status x = .bin)
    (hm : IsExtremeValue d a s.pay (s.comp x) s.clock) : Inv d a (activateComp s x) := by
  have hpay : (activateComp s x).pay = s.pay := rfl
  have hclk : (activateComp s x).clock = s.clock := rfl
  have hT : (activateComp s x).T = s.T := rfl
  have hroot : (activateComp s x).root = s.root ∪ s.comp x := rfl
  have hin : ∀ y ∈ s.comp x, (activateComp s x).status y = .active := fun y h => b1_st_in h
  have hout : ∀ y ∉ s.comp x, (activateComp s x).status y = s.status y := fun y h => b1_st_out h
  have hcomp : ∀ y, (activateComp s x).comp y = s.comp y := fun y => rfl
  generalize activateComp s x = s' at hpay hclk hT hroot hin hout hcomp
  have hCbin : ∀ y ∈ s.comp x, s.status y = .bin := fun y hy => (hI.status_comp hy).trans hx
  have hCh0 : s.comp x = h0Component a x := hI.bin_comp hx
  have hset : ∀ w, Settled s' w ↔ Settled s w := by
    intro w
    by_cases h : w ∈ s.comp x
    · unfold Settled; rw [hin w h, hCbin w h]; simp
    · unfold Settled; rw [hout w h]
  refine
  { core := hpay ▸ hI.core
    t0 := hT ▸ hI.t0
    tight := ?_
    homog := ?_
    nonfund := ?_
    binT := ?_
    level := ?_
    root := ?_
    active := ?_
    cert := b1_cert_congr hpay hclk hset hI.cert
    clock0 := hclk ▸ hI.clock0 }
  · intro e he; rw [hT] at he; rw [hpay]; exact hI.tight e he
  · intro e he
    rw [hT] at he
    by_cases h1 : Sum.inl e.1 ∈ s.comp x
    · have h2 := (b1_edge_comp he x).1 h1
      rw [hin _ h1, hin _ h2]
    · have h2 : Sum.inr e.2 ∉ s.comp x := fun h => h1 ((b1_edge_comp he x).2 h)
      rw [hout _ h1, hout _ h2]; exact hI.homog e he
  · intro y hy
    have := hI.nonfund y hy
    by_cases h : y ∈ s.comp x
    · exact absurd (this.symm.trans (hCbin y h)) (by decide)
    · rw [hout _ h]; exact this
  · intro e he he0
    rw [hT] at he
    by_cases h : Sum.inl e.1 ∈ s.comp x
    · rw [hin _ h]; decide
    · rw [hout _ h]; exact hI.binT e he he0
  · intro y hy
    rw [hclk, hpay]
    by_cases h : y ∈ s.comp x
    · exact hI.level y (Or.inl (hCbin y h))
    · rw [hout y h] at hy; exact hI.level y hy
  · intro y hy
    rw [hroot] at hy
    by_cases h : y ∈ s.comp x
    · exact hin y h
    · rw [hout y h]
      rcases hy with hy | hy
      · exact hI.root y hy
      · exact absurd hy h
  · intro y hy
    by_cases h : y ∈ s.comp x
    · have hcy : s.comp y = s.comp x := comp_eq_of_mem h
      obtain ⟨⟨w, hwC, -, hwp⟩, -⟩ := hm
      refine ⟨sideOf w, x, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcomp, hcy]; exact mem_comp_self' _ _
      · rw [hcomp, hcy, hroot, ← hCh0]
        ext w'
        exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, Or.inr h1⟩⟩
      · refine ⟨w, by rw [← hCh0]; exact hwC, rfl, ?_⟩
        rw [hpay, hclk]; exact hwp
      · intro w' hw' hnr _
        exfalso; apply hnr
        rw [hroot]; right; rw [hcomp, hcy] at hw'; exact hw'
      · intro w' hw'
        have : w' ∈ h0Component a x := by rw [← hCh0, ← hcy, ← hcomp]; exact hw'
        exact oreach_of_h0 this
    · have hy' : s.status y = .active := by rw [hout y h] at hy; exact hy
      obtain ⟨σ, r, hr, hrt, hwit, hstr, hor⟩ := hI.active y hy'
      have hdisj : ∀ w ∈ s.comp y, w ∉ s.comp x := by
        intro w hw hwC
        apply h
        show y ∈ compOf s.T x
        rw [← comp_eq_of_mem hwC, comp_eq_of_mem hw]
        exact mem_comp_self' _ _
      refine ⟨σ, r, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcomp]; exact hr
      · rw [hcomp, hroot, ← hrt]
        ext w
        simp only [Set.mem_inter_iff, Set.mem_union]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact ⟨h1, h2⟩
          · exact absurd h2 (hdisj w h1)
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
      · rw [hpay, hclk]; exact hwit
      · intro w hw hnr hside
        rw [hcomp] at hw
        rw [hpay, hclk]
        exact hstr w hw (fun h' => hnr (by rw [hroot]; exact Or.inl h')) hside
      · intro w hw
        rw [hcomp] at hw
        exact oreach_transfer hI.t0 (fun e he _ => by rw [hT]; exact he) (hor w hw)
theorem inv_processEdge_bin {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    {s : AlgState U V} (hI : Inv d a s) (hbin : ¬ BinReady d a s) {e : U × V} {z z' : U ⊕ V}
    (hl : IsLegitimate_v2 d a s e z z') (hz' : s.status z' = .bin) :
    Inv d a (processEdge a s e z z') := by
  obtain ⟨T', hT', heq⟩ : ∃ T' : Finset (U × V), (∀ f, f ∈ T' ↔ f = e ∨ f ∈ s.T) ∧
      processEdge a s e z z' =
        cleanup a (setStatus { s with T := T' } (compOf T' z) .active) := by
    unfold processEdge
    simp only [hz']
    refine ⟨_, ?_, rfl⟩
    classical
    intro f
    exact Finset.mem_insert
  rcases hl.1 with ⟨hj, -, he0, heT, hfair, hza, -, -, σ'', hext, hside⟩
  set R := compOf T' z with hRdef
  have hTsub : ∀ f ∈ s.T, f ∈ T' := fun f hf => (hT' f).2 (Or.inr hf)
  have he' : e ∈ T' := (hT' e).2 (Or.inl rfl)
  have hzR : z ∈ R := mem_comp_self' _ _
  have hz'R : z' ∈ R := joins_mem_comp he' hj
  have hel : Sum.inl e.1 ∈ R ∧ Sum.inr e.2 ∈ R := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hzR; rw [h2] at hz'R; exact ⟨hzR, hz'R⟩
    · rw [h1] at hzR; rw [h2] at hz'R; exact ⟨hz'R, hzR⟩
  have hDsub : s.comp z ⊆ R := fun w hw => FCI9.reach_mono hTsub hw
  have hzz' : (graphOf T').Reachable z z' := hz'R
  have hC'sub : s.comp z' ⊆ R := fun w hw => hzz'.trans (FCI9.reach_mono hTsub hw)
  have hRmem : ∀ y ∈ R, y ∈ s.comp z ∨ y ∈ s.comp z' := by
    intro y hy
    let S : Set (U ⊕ V) := {w | w ∈ s.comp z ∨ w ∈ s.comp z'}
    have hS : ∀ f ∈ T', (Sum.inl f.1 ∈ S ↔ Sum.inr f.2 ∈ S) := by
      intro f hf
      rcases (hT' f).1 hf with rfl | hf
      · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]
          exact ⟨fun _ => Or.inr (mem_comp_self' _ _), fun _ => Or.inl (mem_comp_self' _ _)⟩
        · rw [← h1, ← h2]
          exact ⟨fun _ => Or.inl (mem_comp_self' _ _), fun _ => Or.inr (mem_comp_self' _ _)⟩
      · exact or_congr (b1_edge_comp hf z) (b1_edge_comp hf z')
    exact (FCI9.closed_reach S hS hy).1 (Or.inl (mem_comp_self' _ _))
  have hRst : ∀ y ∈ R, s.status y = .active ∨ s.status y = .bin := by
    intro y hy
    rcases hRmem y hy with h | h
    · exact Or.inl ((hI.status_comp h).trans hza)
    · exact Or.inr ((hI.status_comp h).trans hz')
  have hRclose : ∀ f ∈ T', (Sum.inl f.1 ∈ R ↔ Sum.inr f.2 ∈ R) := fun f hf => b1_edge_comp hf z
  have hfT : ∀ f ∈ T', Sum.inl f.1 ∉ R → f ∈ s.T := by
    intro f hf hn
    rcases (hT' f).1 hf with rfl | hf
    · exact absurd hel.1 hn
    · exact hf
  have hpay : (cleanup a (setStatus { s with T := T' } R .active)).pay = s.pay := rfl
  have hclk : (cleanup a (setStatus { s with T := T' } R .active)).clock = s.clock := rfl
  have hin : ∀ y ∈ R, (cleanup a (setStatus { s with T := T' } R .active)).status y = .active :=
    fun y h => b1_st_in h
  have hout : ∀ y ∉ R,
      (cleanup a (setStatus { s with T := T' } R .active)).status y = s.status y :=
    fun y h => b1_st_out h
  have hT'' : (cleanup a (setStatus { s with T := T' } R .active)).T = T' := by
    ext f
    rw [b1_cleanup_T]
    refine ⟨fun h => h.1, fun hf => ⟨hf, ?_⟩⟩
    by_cases hf0 : f ∈ tightCore a
    · exact Or.inl hf0
    · right
      by_cases h1 : Sum.inl f.1 ∈ R
      · have h2 := (hRclose f hf).1 h1
        rw [b1_st_in h1, b1_st_in h2]; decide
      · have h2 : Sum.inr f.2 ∉ R := fun h => h1 ((hRclose f hf).2 h)
        have hfs := hfT f hf h1
        rw [b1_st_out h1, b1_st_out h2]
        have hb := hI.binT f hfs hf0
        exact ⟨hb, by rw [← hI.homog f hfs]; exact hb⟩
  have hroot : (cleanup a (setStatus { s with T := T' } R .active)).root = s.root := by
    ext w
    rw [b1_cleanup_root]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    by_cases hw : w ∈ R
    · exact b1_st_in hw
    · rw [b1_st_out hw]; exact hI.root w h
  rw [heq]
  generalize cleanup a (setStatus { s with T := T' } R .active) = s'
    at hpay hclk hin hout hT'' hroot
  have hcomp : ∀ y, s'.comp y = compOf T' y := fun y => by
    show compOf s'.T y = _; rw [hT'']
  have hset : ∀ w, Settled s' w ↔ Settled s w := by
    intro w
    by_cases h : w ∈ R
    · unfold Settled; rw [hin w h]
      rcases hRst w h with h2 | h2 <;> rw [h2] <;> simp
    · unfold Settled; rw [hout w h]
  obtain ⟨σ, r, hAOK⟩ := hI.active z hza
  have hσ : σ'' = σ := Inv.orient ha hI hza hAOK hext
  obtain ⟨hr, hrt, hwit, hstr, hor⟩ := hAOK
  have hC'eq : s.comp z' = h0Component a z' := hI.bin_comp hz'
  have hstrict : ∀ w ∈ s.comp z', d.sgn * s.clock < d.sgn * profit s.pay w := by
    intro w hw
    have hwb : s.status w = .bin := (hI.status_comp hw).trans hz'
    have hle := hI.level w (Or.inl hwb)
    rcases hle.lt_or_eq with hlt | hq
    · exact hlt
    · exfalso
      apply hbin
      refine ⟨z', hz', ⟨w, hw, ?_, (b1_sgn_eq hq).symm⟩, ?_⟩
      · exact essential_of_fund ha (hI.fund_of_ne (by rw [hwb]; decide))
      · intro y hy _
        exact hI.level y (Or.inl ((hI.status_comp hy).trans hz'))
  have hTT : ∀ f ∈ s.T, f ∈ s'.T := fun f hf => by rw [hT'']; exact hTsub f hf
  refine
  { core := hpay ▸ hI.core
    t0 := fun f hf => hTT f (hI.t0 hf)
    tight := ?_
    homog := ?_
    nonfund := ?_
    binT := ?_
    level := ?_
    root := ?_
    active := ?_
    cert := b1_cert_congr hpay hclk hset hI.cert
    clock0 := hclk ▸ hI.clock0 }
  · intro f hf
    rw [hT''] at hf; rw [hpay]
    rcases (hT' f).1 hf with rfl | hf
    · exact hfair
    · exact hI.tight f hf
  · intro f hf
    rw [hT''] at hf
    by_cases h1 : Sum.inl f.1 ∈ R
    · rw [hin _ h1, hin _ ((hRclose f hf).1 h1)]
    · have h2 : Sum.inr f.2 ∉ R := fun h => h1 ((hRclose f hf).2 h)
      rw [hout _ h1, hout _ h2]
      exact hI.homog f (hfT f hf h1)
  · intro y hy
    have := hI.nonfund y hy
    by_cases h : y ∈ R
    · rcases hRst y h with h2 | h2 <;> rw [this] at h2 <;> exact absurd h2 (by decide)
    · rw [hout _ h]; exact this
  · intro f hf hf0
    rw [hT''] at hf
    by_cases h : Sum.inl f.1 ∈ R
    · rw [hin _ h]; decide
    · rw [hout _ h]; exact hI.binT f (hfT f hf h) hf0
  · intro y hy
    rw [hclk, hpay]
    by_cases h : y ∈ R
    · exact hI.level y (hRst y h).symm
    · rw [hout y h] at hy; exact hI.level y hy
  · intro y hy
    rw [hroot] at hy
    by_cases h : y ∈ R
    · exact hin y h
    · rw [hout y h]; exact hI.root y hy
  · intro y hy
    by_cases h : y ∈ R
    · have hcy : s'.comp y = R := by rw [hcomp]; exact comp_eq_of_mem h
      refine ⟨σ, r, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcy]; exact hDsub hr
      · rw [hcy, hroot, ← hrt]
        ext w
        simp only [Set.mem_inter_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases hRmem w h1 with h3 | h3
          · exact ⟨h3, h2⟩
          · have := hI.root w h2
            rw [(hI.status_comp h3).trans hz'] at this
            exact absurd this (by decide)
        · rintro ⟨h1, h2⟩; exact ⟨hDsub h1, h2⟩
      · rw [hpay, hclk]; exact hwit
      · intro w hw hnr hsd
        rw [hcy] at hw
        rw [hroot] at hnr
        rw [hpay, hclk]
        rcases hRmem w hw with h3 | h3
        · exact hstr w h3 hnr hsd
        · exact hstrict w h3
      · intro w hw
        rw [hcy] at hw
        have hrz : OReach d a s' σ r z :=
          oreach_transfer hI.t0 (fun f hf _ => hTT f hf) (hor z (mem_comp_self' _ _))
        rcases hRmem w hw with h3 | h3
        · exact oreach_transfer hI.t0 (fun f hf _ => hTT f hf) (hor w h3)
        · have hstep : OStep d a s' σ z z' :=
            Or.inr ⟨e, by rw [hT'']; exact he', hj, by rw [← hσ]; exact hside⟩
          have h0 : w ∈ h0Component a z' := by rw [← hC'eq]; exact h3
          exact (hrz.tail hstep).trans (oreach_of_h0 h0)
    · have hy' : s.status y = .active := by rw [hout y h] at hy; exact hy
      have hcy : s'.comp y = s.comp y := by
        rw [hcomp]
        ext w
        constructor
        · intro hw
          exact FCI9.reach_restrict (T := T') (T2 := s.T) Rᶜ
            (fun f hf => not_congr (hRclose f hf)) (fun f hf hn => hfT f hf hn) h hw
        · intro hw; exact FCI9.reach_mono hTsub hw
      obtain ⟨σ1, r1, hr1, hrt1, hwit1, hstr1, hor1⟩ := hI.active y hy'
      refine ⟨σ1, r1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcy]; exact hr1
      · rw [hcy, hroot]; exact hrt1
      · rw [hpay, hclk]; exact hwit1
      · intro w hw hnr hsd
        rw [hcy] at hw; rw [hroot] at hnr; rw [hpay, hclk]
        exact hstr1 w hw hnr hsd
      · intro w hw
        rw [hcy] at hw
        exact oreach_transfer hI.t0 (fun f hf _ => hTT f hf) (hor1 w hw)
end FCV2
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations
namespace FCV2
variable {U V : Type*} [Fintype U] [Fintype V]
lemma ad_adv_zero (d : Dir) (a : U → V → ℝ) (s : AlgState U V) : advanceBy d a s 0 = s := by
  cases s; simp [advanceBy]
lemma ad_profit_adv (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (t : ℝ) (y : U ⊕ V) :
    profit (advanceBy d a s t).pay y = profit s.pay y + rate d a s y * t := by
  rcases y with i | j <;> rfl
lemma ad_sgn_sq (d : Dir) : d.sgn * d.sgn = 1 := by cases d <;> norm_num [Dir.sgn]
lemma ad_sgn_cases (d : Dir) : d.sgn = 1 ∨ d.sgn = -1 := by cases d <;> simp [Dir.sgn]
lemma ad_sgn_cancel (d : Dir) {x y : ℝ} (h : d.sgn * x = d.sgn * y) : x = y := by
  rcases ad_sgn_cases d with h1 | h1 <;> rw [h1] at h <;> linarith
lemma ad_rate_inactive {d : Dir} {a : U → V → ℝ} {s : AlgState U V} {y : U ⊕ V}
    (h : s.status y ≠ .active) : rate d a s y = 0 := by
  unfold rate; rw [if_neg]; exact fun h' => h h'.1
lemma ad_active_of_rate {d : Dir} {a : U → V → ℝ} {s : AlgState U V} {y : U ⊕ V}
    (h : rate d a s y ≠ 0) : s.status y = .active := by
  by_contra h'; exact h (ad_rate_inactive h')
lemma ad_ess_of_active {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V}
    (hI : Inv d a s) {y : U ⊕ V} (h : s.status y = .active) : IsEssential a y :=
  essential_of_fund ha (hI.fund_of_ne (by rw [h]; decide))
lemma ad_side_opp {σ τ : Side} (h : τ ≠ σ) : τ = σ.opp := by
  cases σ <;> cases τ <;> simp_all [Side.opp]
lemma ad_opp_opp (σ : Side) : σ.opp.opp = σ := by cases σ <;> rfl
lemma ad_opp_ne (σ : Side) : σ.opp ≠ σ := by cases σ <;> simp [Side.opp]
lemma ad_eoo_unique {d : Dir} {a : U → V → ℝ} {p : Payoff U V} {C : Set (U ⊕ V)} {σ σ' : Side}
    (h : ExtremeOnlyOn d a p C σ) (h' : ExtremeOnlyOn d a p C σ') : σ' = σ := by
  by_contra hne
  have := ad_side_opp hne
  subst this
  exact h'.2 (by rw [ad_opp_opp]; exact h.1)
lemma ad_rate_of_eoo {d : Dir} {a : U → V → ℝ} {t : AlgState U V} {y : U ⊕ V} {σ : Side}
    (hy : t.status y = .active) (he : IsEssential a y) (h : ExtremeOnlyOn d a t.pay (t.comp y) σ) :
    rate d a t y = if sideOf y = σ then d.sgn else -d.sgn := by
  unfold rate
  rw [if_pos ⟨hy, he⟩]
  by_cases hs : sideOf y = σ
  · rw [if_pos (by rw [hs]; exact h), if_pos hs]
  · have hs' := ad_side_opp hs
    have h1 : ¬ ExtremeOnlyOn d a t.pay (t.comp y) (sideOf y) := by
      intro h2; exact hs (ad_eoo_unique h h2)
    rw [if_neg h1, if_pos (by rw [hs', ad_opp_opp]; exact h), if_neg hs]
lemma ad_ite_vals (d : Dir) (P : Prop) [Decidable P] :
    (if P then d.sgn else -d.sgn) = 1 ∨ (if P then d.sgn else -d.sgn) = -1 := by
  rcases ad_sgn_cases d with h | h <;> split_ifs <;> simp [h]
lemma ad_ite_neg_iff (d : Dir) (σ : Side) (x : U ⊕ V) :
    (if sideOf x = σ then d.sgn else -d.sgn) < 0 ↔ sideOf x = decreasingSide d σ := by
  cases d <;> by_cases h : sideOf x = σ <;> simp only [Dir.sgn, decreasingSide, h, if_true, if_false]
  all_goals first
    | (norm_num; done)
    | (norm_num; exact fun h' => ad_opp_ne σ h'.symm)
    | (norm_num; exact ad_side_opp h)
    | (norm_num; exact h)
    | (constructor <;> intro h' <;> first | (exfalso; exact ad_opp_ne σ h'.symm) | exact absurd h' (by norm_num) | exact h | exact ad_side_opp h)
lemma ad_ite_sgn_mul (d : Dir) (P : Prop) [Decidable P] (t : ℝ) :
    d.sgn * ((if P then d.sgn else -d.sgn) * t) = if P then t else -t := by
  have := ad_sgn_sq d
  split_ifs
  · rw [← mul_assoc, this, one_mul]
  · rw [neg_mul, mul_neg, ← mul_assoc, this, one_mul]
lemma ad_joins_side {e : U × V} {z z' : U ⊕ V} (hj : Joins e z z') : sideOf z' ≠ sideOf z := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sideOf]
lemma ad_settled_ne {s : AlgState U V} {y : U ⊕ V} (h : Settled s y) : s.status y ≠ .active := by
  rcases h with h | h <;> rw [h] <;> decide
lemma ad_ext_unique {d : Dir} {a : U → V → ℝ} {p : Payoff U V} {C : Set (U ⊕ V)} {m m' : ℝ}
    (h : IsExtremeValue d a p C m) (h' : IsExtremeValue d a p C m') : m = m' := by
  obtain ⟨⟨x, hx, hxe, hxm⟩, hall⟩ := h
  obtain ⟨⟨x', hx', hxe', hxm'⟩, hall'⟩ := h'
  have h1 := hall x' hx' hxe'
  have h2 := hall' x hx hxe
  rw [hxm'] at h1; rw [hxm] at h2
  exact ad_sgn_cancel d (le_antisymm h1 h2)
section ctx
variable {d : Dir} {a : U → V → ℝ} {s : AlgState U V}
lemma ad_nofr (hno : ¬ AnyEvent_v2 d a s) {x : U ⊕ V} (hx : s.status x = .active) :
    ¬ IsFullyRepaired d a s.pay (s.comp x) :=
  fun h => hno (Or.inr (Or.inl ⟨x, hx, h⟩))
lemma ad_comp_eq {x y : U ⊕ V} (hy : y ∈ s.comp x) : s.comp y = s.comp x := comp_eq_of_mem hy
lemma ad_rate_s (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s)
    {x : U ⊕ V} (hx : s.status x = .active) {σ : Side} {r : U ⊕ V} (hσ : ActiveOKσ d a s x σ r)
    {y : U ⊕ V} (hy : y ∈ s.comp x) : rate d a s y = if sideOf y = σ then d.sgn else -d.sgn := by
  have hya : s.status y = .active := (hI.status_comp hy).trans hx
  have hye := ad_ess_of_active ha hI hya
  have h := hI.extremeOnly ha hx hσ (ad_nofr hno hx)
  rw [← ad_comp_eq hy] at h
  exact ad_rate_of_eoo hya hye h
lemma ad_root_mem (hI : Inv d a s) {x : U ⊕ V} {σ : Side} {r : U ⊕ V} (hσ : ActiveOKσ d a s x σ r)
    {y : U ⊕ V} (hy : y ∈ h0Component a r) : y ∈ s.comp x := by
  have h1 := h0_sub_comp hI.t0 r hy
  have h2 : compOf s.T r = s.comp x := comp_eq_of_mem hσ.1
  rw [h2] at h1; exact h1
lemma ad_ext_t (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s)
    {x : U ⊕ V} (hx : s.status x = .active) {σ : Side} {r : U ⊕ V} (hσ : ActiveOKσ d a s x σ r)
    {t : ℝ} (hgap : ∀ y ∈ s.comp x, IsEssential a y → sideOf y ≠ σ →
      2 * t ≤ d.sgn * profit s.pay y - d.sgn * s.clock) :
    IsExtremeValue d a (advanceBy d a s t).pay (s.comp x) (advanceBy d a s t).clock ∧
      ExtremeOn d a (advanceBy d a s t).pay (s.comp x) σ := by
  obtain ⟨y0, hy0h, hy0s, hy0p⟩ := hσ.2.2.1
  have hy0 := ad_root_mem hI hσ hy0h
  have hy0e := ad_ess_of_active ha hI ((hI.status_comp hy0).trans hx)
  have hval : profit (advanceBy d a s t).pay y0 = (advanceBy d a s t).clock := by
    rw [ad_profit_adv, ad_rate_s ha hI hno hx hσ hy0, if_pos hy0s, hy0p]; rfl
  have hall : ∀ y ∈ s.comp x, IsEssential a y →
      d.sgn * (advanceBy d a s t).clock ≤ d.sgn * profit (advanceBy d a s t).pay y := by
    intro y hy he
    rw [ad_profit_adv, ad_rate_s ha hI hno hx hσ hy, mul_add, ad_ite_sgn_mul]
    show d.sgn * (s.clock + d.sgn * t) ≤ _
    rw [mul_add, ← mul_assoc, ad_sgn_sq, one_mul]
    have hl := hI.level y (Or.inr ((hI.status_comp hy).trans hx))
    split_ifs with hs
    · linarith
    · have := hgap y hy he hs; linarith
  exact ⟨⟨⟨y0, hy0, hy0e, hval⟩, hall⟩, ⟨_, ⟨⟨y0, hy0, hy0e, hval⟩, hall⟩, y0, hy0, hy0s, hy0e, hval⟩⟩
lemma ad_level_t (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s)
    {x : U ⊕ V} (hx : s.status x = .active) {σ : Side} {r : U ⊕ V} (hσ : ActiveOKσ d a s x σ r)
    {y : U ⊕ V} (hy : y ∈ s.comp x) (t : ℝ) :
    d.sgn * profit (advanceBy d a s t).pay y =
      d.sgn * profit s.pay y + (if sideOf y = σ then t else -t) := by
  rw [ad_profit_adv, ad_rate_s ha hI hno hx hσ hy, mul_add, ad_ite_sgn_mul]
lemma ad_clock_t (t : ℝ) : d.sgn * (advanceBy d a s t).clock = d.sgn * s.clock + t := by
  show d.sgn * (s.clock + d.sgn * t) = _
  rw [mul_add, ← mul_assoc, ad_sgn_sq, one_mul]
lemma ad_eoo_t (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s)
    {x : U ⊕ V} (hx : s.status x = .active) {σ : Side} {r : U ⊕ V} (hσ : ActiveOKσ d a s x σ r)
    {t : ℝ} (hgap : ∀ y ∈ s.comp x, IsEssential a y → sideOf y ≠ σ →
      2 * t < d.sgn * profit s.pay y - d.sgn * s.clock) :
    ExtremeOnlyOn d a (advanceBy d a s t).pay (s.comp x) σ := by
  have hext := ad_ext_t ha hI hno hx hσ (t := t) (fun y hy he hs => (hgap y hy he hs).le)
  refine ⟨hext.2, ?_⟩
  rintro ⟨m, hm, w, hw, hws, hwe, hwm⟩
  have hmc := ad_ext_unique hm hext.1
  have hs : sideOf w ≠ σ := by rw [hws]; exact ad_opp_ne σ
  have h1 := ad_level_t ha hI hno hx hσ hw t
  rw [if_neg hs, hwm, hmc, ad_clock_t] at h1
  have := hgap w hw hwe hs
  linarith
lemma ad_eoo_of_nfr (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s)
    {x : U ⊕ V} (hx : s.status x = .active) {σ : Side} {r : U ⊕ V} (hσ : ActiveOKσ d a s x σ r)
    {t : ℝ} (hgap : ∀ y ∈ s.comp x, IsEssential a y → sideOf y ≠ σ →
      2 * t ≤ d.sgn * profit s.pay y - d.sgn * s.clock)
    (hnfr : ¬ IsFullyRepaired d a (advanceBy d a s t).pay (s.comp x)) :
    ExtremeOnlyOn d a (advanceBy d a s t).pay (s.comp x) σ := by
  have hext := ad_ext_t ha hI hno hx hσ hgap
  refine ⟨hext.2, fun h => hnfr ?_⟩
  cases σ
  · exact ⟨hext.2, h⟩
  · exact ⟨h, hext.2⟩
def ad_Struct (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (t : ℝ) : Prop :=
  ∀ x, s.status x = .active → ∀ σ r, ActiveOKσ d a s x σ r →
    ExtremeOnlyOn d a (advanceBy d a s t).pay (s.comp x) σ
lemma ad_rate_t (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s) {t : ℝ}
    (hst : ad_Struct d a s t) (y : U ⊕ V) : rate d a (advanceBy d a s t) y = rate d a s y := by
  by_cases hy : s.status y = .active
  · obtain ⟨σ, r, hσ⟩ := hI.active y hy
    have he := ad_ess_of_active ha hI hy
    rw [ad_rate_of_eoo (t := advanceBy d a s t) hy he (hst y hy σ r hσ),
      ad_rate_s ha hI hno hy hσ (mem_comp_self' _ _)]
  · rw [ad_rate_inactive (s := advanceBy d a s t) hy, ad_rate_inactive hy]
lemma ad_bin_gap (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s)
    {x : U ⊕ V} (hx : s.status x = .bin) : d.sgn * s.clock < d.sgn * profit s.pay x := by
  refine lt_of_le_of_ne (hI.level x (Or.inl hx)) (fun heq => hno (Or.inl ⟨x, hx, ?_⟩))
  have hxe : IsEssential a x := essential_of_fund ha (hI.fund_of_ne (by rw [hx]; decide))
  refine ⟨⟨x, mem_comp_self' _ _, hxe, (ad_sgn_cancel d heq).symm⟩, fun y hy _ => ?_⟩
  exact hI.level y (Or.inl ((hI.status_comp hy).trans hx))
lemma ad_opp_gap (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s)
    {x : U ⊕ V} (hx : s.status x = .active) {σ : Side} {r : U ⊕ V} (hσ : ActiveOKσ d a s x σ r)
    {y : U ⊕ V} (hy : y ∈ s.comp x) (he : IsEssential a y) (hs : sideOf y ≠ σ) :
    d.sgn * s.clock < d.sgn * profit s.pay y := by
  refine lt_of_le_of_ne (hI.level y (Or.inr ((hI.status_comp hy).trans hx))) (fun heq => ?_)
  have hext := hI.active_extreme ha hx hσ
  have h2 : ExtremeOn d a s.pay (s.comp x) σ.opp :=
    ⟨_, hext.1, y, hy, ad_side_opp hs, he, (ad_sgn_cancel d heq).symm⟩
  apply ad_nofr hno hx
  cases σ
  · exact ⟨hext.2, h2⟩
  · exact ⟨h2, hext.2⟩
end ctx
section ctx2
variable {d : Dir} {a : U → V → ℝ} {s : AlgState U V}
lemma ad_rate_pm (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s)
    (y : U ⊕ V) : rate d a s y = 1 ∨ rate d a s y = -1 ∨ rate d a s y = 0 := by
  by_cases hy : s.status y = .active
  · obtain ⟨σ, r, hσ⟩ := hI.active y hy
    rw [ad_rate_s ha hI hno hy hσ (mem_comp_self' _ _)]
    rcases ad_ite_vals d (sideOf y = σ) with h | h <;> simp [h]
  · right; right; exact ad_rate_inactive hy
lemma ad_rate_neg (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s)
    {z : U ⊕ V} (hz : rate d a s z < 0) : rate d a s z = -1 := by
  rcases ad_rate_pm ha hI hno z with h | h | h
  · rw [h] at hz; norm_num at hz
  · exact h
  · rw [h] at hz; norm_num at hz
lemma ad_legit (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s) {t : ℝ}
    (hst : ad_Struct d a s t) {e : U × V} {z z' : U ⊕ V} (hj : Joins e z z')
    (hpos : 0 < a e.1 e.2) (hz : rate d a s z < 0) (hsum : rate d a s z + rate d a s z' < 0)
    (hfair : IsFairlyPaid a (advanceBy d a s t).pay e) :
    IsLegitimate_v2 d a (advanceBy d a s t) e z z' := by
  have hza : s.status z = .active := ad_active_of_rate (ne_of_lt hz)
  have hze := ad_ess_of_active ha hI hza
  obtain ⟨σ, r, hσ⟩ := hI.active z hza
  have hrz := ad_rate_s ha hI hno hza hσ (mem_comp_self' _ _)
  have hdec : sideOf z = decreasingSide d σ := (ad_ite_neg_iff d σ z).1 (hrz ▸ hz)
  have hsd := ad_joins_side hj
  have hz'nc : z' ∉ s.comp z := by
    intro hmem
    have hrz' := ad_rate_s ha hI hno hza hσ hmem
    rw [hrz, hrz'] at hsum
    by_cases h1 : sideOf z = σ
    · have h2 : ¬ sideOf z' = σ := fun h => hsd (h.trans h1.symm)
      rw [if_pos h1, if_neg h2] at hsum; linarith
    · have h2 : sideOf z' = σ := by
        rw [ad_side_opp hsd, ad_side_opp h1, ad_opp_opp]
      rw [if_neg h1, if_pos h2] at hsum; linarith
  have hedge : e ∈ edges a := by simp [edges, hpos]
  refine ⟨⟨hj, hedge, fun he => hz'nc (joins_mem_comp (hI.t0 he) hj),
    fun he => hz'nc (joins_mem_comp he hj), hfair, hza, hze, hz'nc, σ, hst z hza σ r hσ, hdec⟩, ?_⟩
  intro hz'a
  obtain ⟨σ', r', hσ'⟩ := hI.active z' hz'a
  have hrz' := ad_rate_s ha hI hno hz'a hσ' (mem_comp_self' _ _)
  refine ⟨σ', hst z' hz'a σ' r' hσ', (ad_ite_neg_iff d σ' z').1 ?_⟩
  have hr' : rate d a s z' < 0 := by
    have hm := ad_rate_neg ha hI hno hz
    rcases ad_ite_vals d (sideOf z' = σ') with h' | h' <;> rw [h'] at hrz' <;> linarith
  rw [hrz'] at hr'; exact hr'
lemma ad_rate_pair (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s)
    {e : U × V} (he : e ∈ s.T) : rate d a s (Sum.inl e.1) + rate d a s (Sum.inr e.2) = 0 := by
  by_cases hx : s.status (Sum.inl e.1) = .active
  · obtain ⟨σ, r, hσ⟩ := hI.active _ hx
    have hmem : Sum.inr e.2 ∈ s.comp (Sum.inl e.1) := joins_mem_comp he (Or.inl ⟨rfl, rfl⟩)
    rw [ad_rate_s ha hI hno hx hσ (mem_comp_self' _ _), ad_rate_s ha hI hno hx hσ hmem]
    cases σ <;> simp [sideOf]
  · have hy : s.status (Sum.inr e.2) ≠ .active := by rw [← hI.homog e he]; exact hx
    rw [ad_rate_inactive hx, ad_rate_inactive hy]; norm_num
lemma ad_rate_sum (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s) :
    ∑ i, rate d a s (Sum.inl i) + ∑ j, rate d a s (Sum.inr j) = 0 := by
  obtain ⟨P, hP⟩ := exists_maxMatching ha
  rw [sum_profit_eq_matching ha P hP (rate d a s) (fun x hx => by
    unfold rate; rw [if_neg]; exact fun h => hx h.2)]
  apply Finset.sum_eq_zero
  intro e he
  have hT : e ∈ tightCore a := by
    simp only [tightCore, Finset.mem_filter]
    exact ⟨hP.2.1 he, P, hP, he⟩
  exact ad_rate_pair ha hI hno (hI.t0 hT)
lemma ad_B2 (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s) {δ : ℝ}
    (hnev : ∀ t, 0 ≤ t → t < δ → ¬ AnyEvent_v2 d a (advanceBy d a s t))
    {x : U ⊕ V} (hx : s.status x = .active) {σ : Side} {r : U ⊕ V} (hσ : ActiveOKσ d a s x σ r) :
    ∀ y ∈ s.comp x, IsEssential a y → sideOf y ≠ σ →
      2 * δ ≤ d.sgn * profit s.pay y - d.sgn * s.clock := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨y1, hy1, hy1e, hy1s, hy1lt⟩ := hcon
  let S := Finset.univ.filter (fun y => y ∈ s.comp x ∧ IsEssential a y ∧ sideOf y ≠ σ)
  have hne : S.Nonempty := ⟨y1, by simp [S, hy1, hy1e, hy1s]⟩
  obtain ⟨y, hyS, hmin⟩ := S.exists_min_image (fun y => d.sgn * profit s.pay y) hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
  obtain ⟨hy, hye, hys⟩ := hyS
  have hmin' : ∀ w ∈ s.comp x, IsEssential a w → sideOf w ≠ σ →
      d.sgn * profit s.pay y ≤ d.sgn * profit s.pay w := fun w hw hwe hws =>
    hmin w (by simp [S, hw, hwe, hws])
  set t := (d.sgn * profit s.pay y - d.sgn * s.clock) / 2 with ht
  have hpos := ad_opp_gap ha hI hno hx hσ hy hye hys
  have hle := hmin' y1 hy1 hy1e hy1s
  have hext := ad_ext_t ha hI hno hx hσ (t := t) (fun w hw hwe hws => by
    have := hmin' w hw hwe hws; rw [ht]; linarith)
  apply hnev t (by rw [ht]; linarith) (by rw [ht]; linarith)
  refine Or.inr (Or.inl ⟨x, hx, ?_⟩)
  have h2 : ExtremeOn d a (advanceBy d a s t).pay (s.comp x) σ.opp := by
    refine ⟨_, hext.1, y, hy, ad_side_opp hys, hye, ad_sgn_cancel d ?_⟩
    rw [ad_level_t ha hI hno hx hσ hy, if_neg hys, ad_clock_t, ht]; ring
  cases σ
  · exact ⟨hext.2, h2⟩
  · exact ⟨h2, hext.2⟩
lemma ad_B1 (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s) {δ : ℝ}
    (hnev : ∀ t, 0 ≤ t → t < δ → ¬ AnyEvent_v2 d a (advanceBy d a s t)) :
    ∀ x, s.status x = .bin → d.sgn * s.clock + δ ≤ d.sgn * profit s.pay x := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨x1, hx1, hlt⟩ := hcon
  let S := Finset.univ.filter (fun y => s.status y = .bin)
  obtain ⟨y, hyS, hmin⟩ := S.exists_min_image (fun y => d.sgn * profit s.pay y) ⟨x1, by simp [S, hx1]⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
  have hpos := ad_bin_gap ha hI hno hyS
  have hle := hmin x1 (by simp [S, hx1])
  set t := d.sgn * profit s.pay y - d.sgn * s.clock with ht
  apply hnev t (by rw [ht]; linarith) (by rw [ht]; linarith)
  refine Or.inl ⟨y, hyS, ⟨y, mem_comp_self' _ _,
    essential_of_fund ha (hI.fund_of_ne (by rw [hyS]; decide)), ?_⟩, ?_⟩
  · apply ad_sgn_cancel d
    rw [ad_profit_adv, ad_rate_inactive (by rw [hyS]; decide), ad_clock_t, ht]; ring
  · intro w hw _
    have hwb : s.status w = .bin := (hI.status_comp hw).trans hyS
    rw [ad_profit_adv, ad_rate_inactive (by rw [hwb]; decide), ad_clock_t, ht]
    have := hmin w (by simp [S, hwb]); simp only [zero_mul, add_zero]; linarith
lemma ad_struct_of (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s) {δ : ℝ}
    (hB2 : ∀ x, s.status x = .active → ∀ σ r, ActiveOKσ d a s x σ r →
      ∀ y ∈ s.comp x, IsEssential a y → sideOf y ≠ σ →
        2 * δ ≤ d.sgn * profit s.pay y - d.sgn * s.clock)
    {t : ℝ} (ht : t < δ) : ad_Struct d a s t := fun x hx σ r hσ =>
  ad_eoo_t ha hI hno hx hσ (fun y hy he hs => by have := hB2 x hx σ r hσ y hy he hs; linarith)
lemma ad_fair_iff {t : ℝ} (i : U) (j : V) :
    IsFairlyPaid a (advanceBy d a s t).pay (i, j) ↔
      s.pay.1 i + s.pay.2 j + (rate d a s (Sum.inl i) + rate d a s (Sum.inr j)) * t = a i j := by
  unfold IsFairlyPaid advanceBy; dsimp only
  constructor <;> intro h <;> linarith
lemma ad_B3 (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s) {δ : ℝ}
    (hnev : ∀ t, 0 ≤ t → t < δ → ¬ AnyEvent_v2 d a (advanceBy d a s t))
    (hst : ∀ t, t < δ → ad_Struct d a s t) (i : U) (j : V) (hpos : 0 < a i j)
    (hneg : rate d a s (Sum.inl i) + rate d a s (Sum.inr j) < 0) :
    a i j ≤ s.pay.1 i + s.pay.2 j + (rate d a s (Sum.inl i) + rate d a s (Sum.inr j)) * δ := by
  by_contra hcon
  push Not at hcon
  set ρ := rate d a s (Sum.inl i) + rate d a s (Sum.inr j) with hρ
  have hsl := core_edge hI.core i j
  set t := (s.pay.1 i + s.pay.2 j - a i j) / (-ρ) with ht
  have hρpos : 0 < -ρ := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hρpos.le
  have htδ : t < δ := by
    rw [ht, div_lt_iff₀ hρpos]; nlinarith
  have hfair : IsFairlyPaid a (advanceBy d a s t).pay (i, j) := by
    rw [ad_fair_iff]
    have : t * (-ρ) = s.pay.1 i + s.pay.2 j - a i j := by rw [ht, div_mul_cancel₀ _ hρpos.ne']
    rw [← hρ]; linarith
  apply hnev t ht0 htδ
  refine Or.inr (Or.inr ?_)
  by_cases hi : rate d a s (Sum.inl i) < 0
  · exact ⟨(i, j), _, _, ad_legit ha hI hno (hst t htδ) (Or.inl ⟨rfl, rfl⟩) hpos hi hneg hfair⟩
  · have hj : rate d a s (Sum.inr j) < 0 := by linarith
    exact ⟨(i, j), _, _, ad_legit ha hI hno (hst t htδ) (Or.inr ⟨rfl, rfl⟩) hpos hj
      (by linarith) hfair⟩
lemma ad_B4 (ha : ∀ i j, 0 ≤ a i j) (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s) {δ θ' : ℝ}
    (hδ : 0 < δ)
    (hnev : ∀ t, 0 ≤ t → t < δ → ¬ StopAt d a θ' (advanceBy d a s t))
    (hst : ∀ t, t < δ → ad_Struct d a s t) (z : U ⊕ V) (hz : rate d a s z < 0) :
    θ' ≤ profit s.pay z - δ := by
  by_contra hcon
  push Not at hcon
  have hza : s.status z = .active := ad_active_of_rate (ne_of_lt hz)
  have hze := ad_ess_of_active ha hI hza
  have hm1 := ad_rate_neg ha hI hno hz
  by_cases h0 : profit s.pay z ≤ θ'
  · apply hnev 0 le_rfl hδ
    rw [ad_adv_zero]; exact ⟨z, hza, hze, hz, h0⟩
  · push Not at h0
    set t := profit s.pay z - θ' with ht
    apply hnev t (by linarith) (by linarith)
    refine ⟨z, hza, hze, by rw [ad_rate_t ha hI hno (hst t (by linarith))]; exact hz, ?_⟩
    rw [ad_profit_adv, hm1, ht]; linarith
end ctx2
lemma ad_sgn_up {d : Dir} (h : d.sgn = 1) : d = .up := by cases d <;> simp_all [Dir.sgn]; norm_num at h
lemma ad_sgn_down {d : Dir} (h : d.sgn = -1) : d = .down := by
  cases d
  · simp only [Dir.sgn] at h; norm_num at h
  · rfl
theorem inv_advance {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) (θ : Option ℝ)
    (hθ : d = .down → ∃ θ', θ = some θ' ∧ 0 ≤ θ') {s : AlgState U V} (hI : Inv d a s)
    (hrun : Running s) (hno : ¬ AnyEvent_v2 d a s) (hstop : ¬ stopOf d a θ s) {δ : ℝ}
    (hδ : 0 < δ)
    (hmid : ∀ δ' ∈ Set.Ioo 0 δ,
      ¬ AnyEvent_v2 d a (advanceBy d a s δ') ∧ ¬ stopOf d a θ (advanceBy d a s δ')) :
    Inv d a (advanceBy d a s δ) := by
  have hnev : ∀ t, 0 ≤ t → t < δ →
      ¬ AnyEvent_v2 d a (advanceBy d a s t) ∧ ¬ stopOf d a θ (advanceBy d a s t) := by
    intro t ht0 htδ
    rcases ht0.lt_or_eq with h | h
    · exact hmid t ⟨h, htδ⟩
    · subst h; rw [ad_adv_zero]; exact ⟨hno, hstop⟩
  have hB2 := fun x hx σ r hσ => ad_B2 ha hI hno (fun t h0 h1 => (hnev t h0 h1).1) (x := x) hx
    (σ := σ) (r := r) hσ
  have hB1 := ad_B1 ha hI hno (fun t h0 h1 => (hnev t h0 h1).1)
  have hst : ∀ t, t < δ → ad_Struct d a s t := fun t ht => ad_struct_of ha hI hno hB2 ht
  have hB3 := ad_B3 ha hI hno (fun t h0 h1 => (hnev t h0 h1).1) hst
  have hpay : ∀ y, profit (advanceBy d a s δ).pay y = profit s.pay y + rate d a s y * δ :=
    ad_profit_adv d a s δ
  have hsett : ∀ y, Settled s y → profit (advanceBy d a s δ).pay y = profit s.pay y := by
    intro y hy; rw [hpay, ad_rate_inactive (ad_settled_ne hy)]; ring
  have hnn : ∀ y, 0 ≤ profit (advanceBy d a s δ).pay y := by
    intro y
    rw [hpay]
    have h0 := core_nonneg hI.core y
    by_cases hr : 0 ≤ rate d a s y
    · positivity
    · push Not at hr
      have hm1 := ad_rate_neg ha hI hno hr
      have hya := ad_active_of_rate (ne_of_lt hr)
      obtain ⟨σ, r, hσ⟩ := hI.active y hya
      have hrs := ad_rate_s ha hI hno hya hσ (mem_comp_self' _ _)
      rcases ad_sgn_cases d with hs | hs
      · have hd := ad_sgn_up hs
        have hys : sideOf y ≠ σ := by
          intro h; rw [if_pos h, hs] at hrs; rw [hrs] at hr; norm_num at hr
        have := hB2 y hya σ r hσ y (mem_comp_self' _ _) (ad_ess_of_active ha hI hya) hys
        have hc := hI.clock0 hd
        rw [hs] at this; rw [hm1]; linarith
      · obtain ⟨θ', hθ', hθ'0⟩ := hθ (ad_sgn_down hs)
        subst hθ'
        have := ad_B4 ha hI hno hδ (θ' := θ') (fun t h0 h1 => (hnev t h0 h1).2) hst y hr
        rw [hm1]; linarith
  have hcore : (advanceBy d a s δ).pay ∈ core a := by
    apply mem_core_of hnn
    · intro i j
      show a i j ≤ (s.pay.1 i + rate d a s (Sum.inl i) * δ) + (s.pay.2 j + rate d a s (Sum.inr j) * δ)
      by_cases hp : 0 < a i j
      · by_cases hn : rate d a s (Sum.inl i) + rate d a s (Sum.inr j) < 0
        · have := hB3 i j hp hn; linarith
        · push Not at hn
          have := core_edge hI.core i j
          nlinarith
      · push Not at hp
        have h1 := hnn (Sum.inl i); have h2 := hnn (Sum.inr j)
        rw [hpay] at h1 h2
        simp only [profit, Sum.elim_inl, Sum.elim_inr] at h1 h2
        linarith
    · show ∑ i, (s.pay.1 i + rate d a s (Sum.inl i) * δ) +
          ∑ j, (s.pay.2 j + rate d a s (Sum.inr j) * δ) = worth a univ univ
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      have h1 := ad_rate_sum ha hI hno
      have h2 := core_sum hI.core
      calc _ = (∑ i, s.pay.1 i + ∑ j, s.pay.2 j) +
            (∑ i, rate d a s (Sum.inl i) + ∑ j, rate d a s (Sum.inr j)) * δ := by ring
        _ = _ := by rw [h1, h2]; ring
  refine
    { core := hcore
      t0 := hI.t0
      tight := ?_
      homog := hI.homog
      nonfund := hI.nonfund
      binT := hI.binT
      level := ?_
      root := hI.root
      active := ?_
      cert := ?_
      clock0 := ?_ }
  · intro e he
    have h1 := hI.tight e he
    have h2 := ad_rate_pair ha hI hno he
    unfold IsFairlyPaid at h1 ⊢
    show (s.pay.1 e.1 + rate d a s (Sum.inl e.1) * δ) + (s.pay.2 e.2 + rate d a s (Sum.inr e.2) * δ) = _
    have : rate d a s (Sum.inl e.1) * δ + rate d a s (Sum.inr e.2) * δ = 0 := by
      rw [← add_mul, h2, zero_mul]
    linarith
  · intro x hx
    rw [ad_clock_t]
    rcases hx with hx | hx
    · have hx' : s.status x = .bin := hx
      rw [hpay, ad_rate_inactive (by rw [hx']; decide)]
      have := hB1 x hx'; simp only [zero_mul, add_zero]; exact this
    · obtain ⟨σ, r, hσ⟩ := hI.active x hx
      rw [ad_level_t ha hI hno hx hσ (mem_comp_self' _ _)]
      have hl := hI.level x (Or.inr hx)
      split_ifs with hs
      · linarith
      · have := hB2 x hx σ r hσ x (mem_comp_self' _ _) (ad_ess_of_active ha hI hx) hs; linarith
  · intro x hx
    obtain ⟨σ, r, hσ⟩ := hI.active x hx
    obtain ⟨hr, hroot, ⟨y0, hy0h, hy0s, hy0p⟩, hstrict, hreach⟩ := hσ
    refine ⟨σ, r, hr, hroot, ⟨y0, hy0h, hy0s, ?_⟩, ?_, hreach⟩
    · have hy0 := ad_root_mem hI ⟨hr, hroot, ⟨y0, hy0h, hy0s, hy0p⟩, hstrict, hreach⟩ hy0h
      apply ad_sgn_cancel d
      rw [ad_level_t ha hI hno hx ⟨hr, hroot, ⟨y0, hy0h, hy0s, hy0p⟩, hstrict, hreach⟩ hy0,
        if_pos hy0s, ad_clock_t, hy0p]
    · intro y hy hyr hys
      rw [ad_level_t ha hI hno hx ⟨hr, hroot, ⟨y0, hy0h, hy0s, hy0p⟩, hstrict, hreach⟩ hy,
        if_pos hys, ad_clock_t]
      have := hstrict y hy hyr hys; linarith
  · obtain ⟨τ, ρ, hc, h10⟩ := hI.cert
    refine ⟨τ, ρ, fun x hx => ?_, fun x hx hxf => ?_⟩
    · obtain ⟨h1, h2⟩ := hc x hx
      refine ⟨by rw [ad_clock_t]; linarith, fun q hq hqx => ?_⟩
      rw [hsett x hx] at hqx ⊢
      obtain ⟨h3, y, hy, hy'⟩ := h2 q hq hqx
      refine ⟨h3, y, hy, ?_⟩
      rw [hsett y hy]; exact hy'
    · obtain ⟨y, hy, hyf, hyp⟩ := h10 x hx hxf
      exact ⟨y, hy, hyf, by rw [hsett y hy]; exact hyp⟩
  · intro hd
    subst hd
    show 0 ≤ s.clock + Dir.sgn .up * δ
    have := hI.clock0 rfl
    simp only [Dir.sgn]; linarith
lemma ad_eoo_nfr {d : Dir} {a : U → V → ℝ} {p : Payoff U V} {C : Set (U ⊕ V)} {σ : Side}
    (h : ExtremeOnlyOn d a p C σ) : ¬ IsFullyRepaired d a p C := by
  rintro ⟨hl, hr⟩
  cases σ
  · exact h.2 hr
  · exact h.2 hl
lemma ad_struct0 {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V}
    (hI : Inv d a s) (hno : ¬ AnyEvent_v2 d a s) : ad_Struct d a s 0 := by
  intro x hx σ r hσ
  rw [ad_adv_zero]
  exact hI.extremeOnly ha hx hσ (ad_nofr hno hx)
lemma ad_joins_rate {d : Dir} {a : U → V → ℝ} {s : AlgState U V} {e : U × V} {z z' : U ⊕ V}
    (hj : Joins e z z') :
    rate d a s (Sum.inl e.1) + rate d a s (Sum.inr e.2) = rate d a s z + rate d a s z' := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · ring
theorem progress {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) (θ : Option ℝ)
    {s : AlgState U V} (hI : Inv d a s) (hrun : Running s) (hno : ¬ AnyEvent_v2 d a s)
    (hstop : ¬ stopOf d a θ s) :
    ∃ δ, 0 < δ ∧
      (∀ δ' ∈ Set.Ioo 0 δ,
        ¬ AnyEvent_v2 d a (advanceBy d a s δ') ∧ ¬ stopOf d a θ (advanceBy d a s δ')) ∧
      (AnyEvent_v2 d a (advanceBy d a s δ) ∨ stopOf d a θ (advanceBy d a s δ)) := by
  classical
  set Lc := d.sgn * s.clock with hLc
  let ρ : U × V → ℝ := fun e => rate d a s (Sum.inl e.1) + rate d a s (Sum.inr e.2)
  let sl : U × V → ℝ := fun e => s.pay.1 e.1 + s.pay.2 e.2 - a e.1 e.2
  let Cb := (Finset.univ.filter (fun y => s.status y = .bin)).image
    (fun y => d.sgn * profit s.pay y - Lc)
  let Ca := (Finset.univ.filter (fun y => s.status y = .active ∧ IsEssential a y ∧
    rate d a s y = -d.sgn)).image (fun y => (d.sgn * profit s.pay y - Lc) / 2)
  let Ce := (Finset.univ.filter (fun e : U × V => 0 < a e.1 e.2 ∧ ρ e < 0)).image
    (fun e => sl e / (-ρ e))
  let Cs := (Finset.univ.filter (fun z => rate d a s z < 0 ∧ θ.isSome)).image
    (fun z => profit s.pay z - θ.getD 0)
  let C := Cb ∪ Ca ∪ Ce ∪ Cs
  have hst0 := ad_struct0 ha hI hno
  have hCa_mem : ∀ x, s.status x = .active → ∀ σ r, ActiveOKσ d a s x σ r →
      ∀ y ∈ s.comp x, IsEssential a y → sideOf y ≠ σ →
        (d.sgn * profit s.pay y - Lc) / 2 ∈ C := by
    intro x hx σ r hσ y hy hye hys
    have hya : s.status y = .active := (hI.status_comp hy).trans hx
    have hry : rate d a s y = -d.sgn := by rw [ad_rate_s ha hI hno hx hσ hy, if_neg hys]
    simp only [C, Ca, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inl (Or.inr ⟨y, ⟨hya, hye, hry⟩, rfl⟩))
  have hne : C.Nonempty := by
    obtain ⟨x, hx | hx⟩ := hrun
    · exact ⟨_, by
        simp only [C, Cb, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))⟩
    · obtain ⟨σ, r, hσ⟩ := hI.active x hx
      have hrf : Fund a r := hI.fund_of_ne (by rw [hI.status_comp hσ.1, hx]; decide)
      obtain ⟨y, hyh, hys⟩ := fund_side ha hrf σ.opp
      have hy := ad_root_mem hI hσ hyh
      have hye := ad_ess_of_active ha hI ((hI.status_comp hy).trans hx)
      exact ⟨_, hCa_mem x hx σ r hσ y hy hye (by rw [hys]; exact ad_opp_ne σ)⟩
  set δ := C.min' hne with hδdef
  have hmin : ∀ c ∈ C, δ ≤ c := fun c hc => C.min'_le c hc
  have hpos : ∀ c ∈ C, 0 < c := by
    intro c hc
    simp only [C, Cb, Ca, Ce, Cs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hc
    rcases hc with ((⟨y, hy, rfl⟩ | ⟨y, ⟨hya, hye, hry⟩, rfl⟩) | ⟨e, ⟨hepos, heneg⟩, rfl⟩) |
      ⟨z, ⟨hz, hθs⟩, rfl⟩
    · have := ad_bin_gap ha hI hno hy; linarith
    · obtain ⟨σ, r, hσ⟩ := hI.active y hya
      have hys : sideOf y ≠ σ := by
        intro h
        rw [ad_rate_s ha hI hno hya hσ (mem_comp_self' _ _), if_pos h] at hry
        rcases ad_sgn_cases d with h' | h' <;> rw [h'] at hry <;> norm_num at hry
      have := ad_opp_gap ha hI hno hya hσ (mem_comp_self' _ _) hye hys; linarith
    · have hsl := core_edge hI.core e.1 e.2
      have hsl' : 0 < sl e := by
        rcases (show 0 ≤ sl e by simp only [sl]; linarith).lt_or_eq with h | h
        · exact h
        · exfalso
          apply hno
          have hfair : IsFairlyPaid a (advanceBy d a s 0).pay (e.1, e.2) := by
            rw [ad_fair_iff]; simp only [sl] at h; linarith
          have hl : ∃ z z', IsLegitimate_v2 d a (advanceBy d a s 0) (e.1, e.2) z z' := by
            by_cases hi : rate d a s (Sum.inl e.1) < 0
            · exact ⟨_, _, ad_legit ha hI hno hst0 (Or.inl ⟨rfl, rfl⟩) hepos hi heneg hfair⟩
            · have hj : rate d a s (Sum.inr e.2) < 0 := by simp only [ρ] at heneg; linarith
              exact ⟨_, _, ad_legit ha hI hno hst0 (Or.inr ⟨rfl, rfl⟩) hepos hj
                (by simp only [ρ] at heneg; linarith) hfair⟩
          rw [ad_adv_zero] at hl
          obtain ⟨z, z', hl⟩ := hl
          exact Or.inr (Or.inr ⟨_, z, z', hl⟩)
      exact div_pos hsl' (by linarith)
    · obtain ⟨θ', rfl⟩ := Option.isSome_iff_exists.1 hθs
      have hza : s.status z = .active := ad_active_of_rate (ne_of_lt hz)
      simp only [Option.getD_some]
      by_contra hc
      push Not at hc
      exact hstop ⟨z, hza, ad_ess_of_active ha hI hza, hz, by linarith⟩
  have hδpos : 0 < δ := hpos δ (C.min'_mem hne)
  have hK1 : ∀ x, s.status x = .active → ∀ σ r, ActiveOKσ d a s x σ r →
      ∀ y ∈ s.comp x, IsEssential a y → sideOf y ≠ σ →
        2 * δ ≤ d.sgn * profit s.pay y - d.sgn * s.clock := by
    intro x hx σ r hσ y hy hye hys
    have := hmin _ (hCa_mem x hx σ r hσ y hy hye hys); rw [← hLc]; linarith
  have hK2 : ∀ y, s.status y = .bin → δ ≤ d.sgn * profit s.pay y - Lc := by
    intro y hy
    apply hmin
    simp only [C, Cb, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inl (Or.inl ⟨y, hy, rfl⟩))
  have hKe : ∀ e : U × V, 0 < a e.1 e.2 → ρ e < 0 → δ ≤ sl e / (-ρ e) := by
    intro e h1 h2
    apply hmin
    simp only [C, Ce, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inr ⟨e, ⟨h1, h2⟩, rfl⟩)
  have hKs : ∀ θ', θ = some θ' → ∀ z, rate d a s z < 0 → δ ≤ profit s.pay z - θ' := by
    intro θ' hθ z hz
    have := hmin (profit s.pay z - θ.getD 0) (by
      simp only [C, Cs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨z, ⟨hz, by rw [hθ]; rfl⟩, rfl⟩)
    rw [hθ] at this; simpa using this
  have hst : ∀ t, t < δ → ad_Struct d a s t := fun t ht => ad_struct_of ha hI hno hK1 ht
  have hlegit_time : ∀ t, ad_Struct d a s t → ∀ e z z',
      IsLegitimate_v2 d a (advanceBy d a s t) e z z' →
      0 < a e.1 e.2 ∧ ρ e < 0 ∧ sl e + ρ e * t = 0 := by
    intro t hstt e z z' hl
    obtain ⟨⟨hj, hedge, -, -, hfair, hza, hze, hz'nc, σ'', heoo, hdec⟩, hv2⟩ := hl
    have hza' : s.status z = .active := hza
    obtain ⟨σ, r, hσ⟩ := hI.active z hza'
    have h1 := ad_eoo_unique (hstt z hza' σ r hσ) heoo
    subst h1
    have hrz : rate d a s z < 0 := by
      rw [ad_rate_s ha hI hno hza' hσ (mem_comp_self' _ _)]; exact (ad_ite_neg_iff d _ z).2 hdec
    have hrz' : rate d a s z' ≤ 0 := by
      by_cases hz'a : s.status z' = .active
      · obtain ⟨σ', hσ'e, hσ'd⟩ := hv2 hz'a
        obtain ⟨σ2, r2, hσ2⟩ := hI.active z' hz'a
        have := ad_eoo_unique (hstt z' hz'a σ2 r2 hσ2) hσ'e
        subst this
        rw [ad_rate_s ha hI hno hz'a hσ2 (mem_comp_self' _ _)]
        exact ((ad_ite_neg_iff d _ z').2 hσ'd).le
      · rw [ad_rate_inactive hz'a]
    have hpos' : 0 < a e.1 e.2 := by simpa [edges] using hedge
    have hρ : ρ e = rate d a s z + rate d a s z' := ad_joins_rate hj
    refine ⟨hpos', by rw [hρ]; linarith, ?_⟩
    have := (ad_fair_iff (s := s) (d := d) (t := t) e.1 e.2).1 hfair
    simp only [sl, ρ]; linarith
  refine ⟨δ, hδpos, fun t ⟨ht0, htδ⟩ => ⟨?_, ?_⟩, ?_⟩
  · rintro (⟨x, hxb, ⟨w, hw, hwe, hwp⟩, -⟩ | ⟨x, hx, hfr⟩ | ⟨e, z, z', hl⟩)
    · have hwb : s.status w = .bin := (hI.status_comp hw).trans hxb
      have := hK2 w hwb
      have h2 : d.sgn * profit (advanceBy d a s t).pay w = d.sgn * (advanceBy d a s t).clock := by
        rw [hwp]
      rw [ad_profit_adv, ad_rate_inactive (by rw [hwb]; decide), ad_clock_t] at h2
      simp only [zero_mul, add_zero] at h2
      linarith
    · obtain ⟨σ, r, hσ⟩ := hI.active x hx
      exact ad_eoo_nfr (hst t htδ x hx σ r hσ) hfr
    · obtain ⟨h1, h2, h3⟩ := hlegit_time t (hst t htδ) e z z' hl
      have := hKe e h1 h2
      rw [le_div_iff₀ (by linarith)] at this
      nlinarith
  · intro hs
    rcases θ with _ | θ'
    · exact hs
    · obtain ⟨z, hza, hze, hrz, hzp⟩ := hs
      rw [ad_rate_t ha hI hno (hst t htδ)] at hrz
      have := hKs θ' rfl z hrz
      rw [ad_profit_adv, ad_rate_neg ha hI hno hrz] at hzp
      linarith
  · have hmem := C.min'_mem hne
    rw [← hδdef] at hmem
    simp only [C, Cb, Ca, Ce, Cs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hmem
    rcases hmem with ((⟨y, hy, hyδ⟩ | ⟨y, ⟨hya, hye, hry⟩, hyδ⟩) | ⟨e, ⟨hepos, heneg⟩, heδ⟩) |
      ⟨z, ⟨hz, hθs⟩, hzδ⟩
    · left; left
      refine ⟨y, hy, ⟨y, mem_comp_self' _ _,
        essential_of_fund ha (hI.fund_of_ne (by rw [hy]; decide)), ?_⟩, fun w hw _ => ?_⟩
      · apply ad_sgn_cancel d
        rw [ad_profit_adv, ad_rate_inactive (by rw [hy]; decide), ad_clock_t, ← hyδ]; ring
      · have hwb : s.status w = .bin := (hI.status_comp hw).trans hy
        rw [ad_profit_adv, ad_rate_inactive (by rw [hwb]; decide), ad_clock_t]
        have := hK2 w hwb; simp only [zero_mul, add_zero]; linarith
    · left; right; left
      obtain ⟨σ, r, hσ⟩ := hI.active y hya
      have hys : sideOf y ≠ σ := by
        intro h
        rw [ad_rate_s ha hI hno hya hσ (mem_comp_self' _ _), if_pos h] at hry
        rcases ad_sgn_cases d with h' | h' <;> rw [h'] at hry <;> norm_num at hry
      have hext := ad_ext_t ha hI hno hya hσ (t := δ) (hK1 y hya σ r hσ)
      have h2 : ExtremeOn d a (advanceBy d a s δ).pay (s.comp y) σ.opp := by
        refine ⟨_, hext.1, y, mem_comp_self' _ _, ad_side_opp hys, hye, ad_sgn_cancel d ?_⟩
        rw [ad_level_t ha hI hno hya hσ (mem_comp_self' _ _), if_neg hys, ad_clock_t, ← hyδ]
        ring
      refine ⟨y, hya, ?_⟩
      cases σ
      · exact ⟨hext.2, h2⟩
      · exact ⟨h2, hext.2⟩
    all_goals
      by_cases hfr : SomeFullyRepaired d a (advanceBy d a s δ)
      · exact Or.inl (Or.inr (Or.inl hfr))
      have hstδ : ad_Struct d a s δ := fun x hx σ r hσ =>
        ad_eoo_of_nfr ha hI hno hx hσ (hK1 x hx σ r hσ) (fun h => hfr ⟨x, hx, h⟩)
    · left; right; right
      have hfair : IsFairlyPaid a (advanceBy d a s δ).pay (e.1, e.2) := by
        rw [ad_fair_iff]
        have : sl e / (-ρ e) * (-ρ e) = sl e := div_mul_cancel₀ _ (by linarith)
        rw [heδ] at this; simp only [sl, ρ] at this ⊢; linarith
      by_cases hi : rate d a s (Sum.inl e.1) < 0
      · exact ⟨_, _, _, ad_legit ha hI hno hstδ (Or.inl ⟨rfl, rfl⟩) hepos hi heneg hfair⟩
      · have hj : rate d a s (Sum.inr e.2) < 0 := by simp only [ρ] at heneg; linarith
        exact ⟨_, _, _, ad_legit ha hI hno hstδ (Or.inr ⟨rfl, rfl⟩) hepos hj
          (by simp only [ρ] at heneg; linarith) hfair⟩
    · right
      obtain ⟨θ', rfl⟩ := Option.isSome_iff_exists.1 hθs
      have hza : s.status z = .active := ad_active_of_rate (ne_of_lt hz)
      refine ⟨z, hza, ad_ess_of_active ha hI hza, by rw [ad_rate_t ha hI hno hstδ]; exact hz, ?_⟩
      rw [ad_profit_adv, ad_rate_neg ha hI hno hz, ← hzδ]
      simp only [Option.getD_some]; linarith
end FCV2
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations
namespace FCV2
variable {U V : Type*} [Fintype U] [Fintype V]
theorem inv_initial {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V}
    (h0 : IsInitial d a s) : Inv d a s := by
  obtain ⟨hcore, hext, hT, hroot, hst⟩ := h0
  have hfund : ∀ x, Fund a x → s.status x = .bin := fun x hx => (hst x).1 hx
  have hnf : ∀ x, ¬ Fund a x → s.status x = .frozen := fun x hx => (hst x).2 hx
  refine
    { core := hcore
      t0 := by rw [hT]
      tight := fun e he => tight_of_core ha hcore (by rw [← hT]; exact he)
      homog := ?_
      nonfund := hnf
      binT := fun e he hne => absurd (by rw [← hT]; exact he) hne
      level := ?_
      root := by rw [hroot]; intro x hx; exact absurd hx (Set.notMem_empty x)
      active := ?_
      cert := ?_
      clock0 := ?_ }
  · intro e he
    rw [hT] at he
    have hmem : Sum.inr e.2 ∈ h0Component a (Sum.inl e.1) := FCI9.reach_of_mem he
    have hiff := fund_of_mem_h0 hmem
    by_cases hf : Fund a (Sum.inl e.1)
    · rw [hfund _ hf, hfund _ (hiff.2 hf)]
    · rw [hnf _ hf, hnf _ (fun h => hf (hiff.1 h))]
  · intro x hx
    have hfx : Fund a x := by
      by_contra h
      rw [hnf x h] at hx
      rcases hx with hx | hx <;> cases hx
    exact hext.2 x (Set.mem_univ x) (essential_of_fund ha hfx)
  · intro x hx
    exfalso
    by_cases hf : Fund a x
    · rw [hfund x hf] at hx; cases hx
    · rw [hnf x hf] at hx; cases hx
  · refine ⟨fun _ => s.clock, fun _ => 0, ?_, ?_⟩
    · intro x hx
      have hfx : ¬ Fund a x := by
        intro hf
        unfold Settled at hx
        rw [hfund x hf] at hx
        rcases hx with hx | hx <;> cases hx
      refine ⟨le_refl _, fun q hq hne => ?_⟩
      exact absurd (const_of_not_fund hfx hq hcore) hne
    · intro x hx hf
      unfold Settled at hx
      rw [hfund x hf] at hx
      rcases hx with hx | hx <;> cases hx
  · intro _
    obtain ⟨⟨x, -, -, hx⟩, -⟩ := hext
    rw [← hx]
    exact core_nonneg hcore x
theorem cert_min {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V}
    (hI : Inv d a s) {q : Payoff U V} (hq : q ∈ core a) {x : U ⊕ V} (hx : Settled s x)
    (hqx : profit q x ≠ profit s.pay x) :
    ∃ y, Settled s y ∧ d.sgn * (profit q y - profit s.pay y) < 0 ∧
      d.sgn * profit s.pay y ≤ d.sgn * s.clock ∧
      ∀ z, Settled s z → profit q z ≠ profit s.pay z →
        d.sgn * profit s.pay y ≤ d.sgn * profit s.pay z := by
  classical
  obtain ⟨τ, ρ, hC, -⟩ := hI.cert
  let S : Finset (U ⊕ V) := Finset.univ.filter (fun z => Settled s z ∧ profit q z ≠ profit s.pay z)
  have hxS : x ∈ S := by simp [S, hx, hqx]
  obtain ⟨m, hmS, hmin⟩ := S.exists_min_image (fun z => toLex (d.sgn * τ z, ρ z)) ⟨x, hxS⟩
  have hmS' : Settled s m ∧ profit q m ≠ profit s.pay m := by simpa [S] using hmS
  have hmin' : ∀ z, Settled s z → profit q z ≠ profit s.pay z →
      d.sgn * τ m < d.sgn * τ z ∨ (d.sgn * τ m = d.sgn * τ z ∧ ρ m ≤ ρ z) := by
    intro z hz hzq
    have := hmin z (by simp [S, hz, hzq])
    exact (Prod.Lex.toLex_le_toLex).1 this
  obtain ⟨hclk, hrest⟩ := hC m hmS'.1
  obtain ⟨-, y, hy, halt⟩ := hrest q hq hmS'.2
  rcases halt with ⟨hpy, hneg⟩ | ⟨hyq, hlt⟩
  · refine ⟨y, hy, hneg, by rw [hpy]; exact hclk, fun z hz hzq => ?_⟩
    rw [hpy]
    have hz1 := ((hC z hz).2 q hq hzq).1
    rcases hmin' z hz hzq with h | ⟨h, -⟩ <;> linarith
  · exfalso
    rcases hmin' y hy hyq with h | ⟨h, h'⟩
    · rcases hlt with h2 | ⟨h2, h3⟩
      · linarith
      · rw [h2] at h; linarith
    · rcases hlt with h2 | ⟨h2, h3⟩
      · linarith
      · omega
lemma lx_sort_decomp {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) {z : ι} (hzS : z ∈ S)
    (hz : ∀ w ∈ S, f z ≤ f w) :
    (S.val.map f).sort (· ≤ ·) = f z :: ((S.erase z).val.map f).sort (· ≤ ·) := by
  have hS : S.val = z ::ₘ (S.erase z).val := by
    rw [Finset.erase_val, Multiset.cons_erase hzS]
  rw [hS, Multiset.map_cons, Multiset.sort_cons]
  intro b hb
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hb
  exact hz w (Finset.mem_of_mem_erase hw)
lemma lx_sort_lex {ι : Type*} [DecidableEq ι] (S : Finset ι) (f g : ι → ℝ) {y : ι} (hy : y ∈ S)
    (hgy : g y < f y) (hmin : ∀ z ∈ S, g z ≠ f z → f y ≤ f z) :
    List.Lex (· < ·) ((S.val.map g).sort (· ≤ ·)) ((S.val.map f).sort (· ≤ ·)) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain ⟨z, hzS, hz⟩ := S.exists_min_image f ⟨y, hy⟩
    by_cases hA : ∃ w ∈ S, g w < f z
    · obtain ⟨w, hwS, hw⟩ := hA
      obtain ⟨w0, hw0S, hw0⟩ := S.exists_min_image g ⟨y, hy⟩
      rw [lx_sort_decomp S g hw0S hw0, lx_sort_decomp S f hzS hz]
      exact List.Lex.rel (lt_of_le_of_lt (hw0 w hwS) hw)
    · push Not at hA
      have hgz : g z = f z := by
        by_contra hne
        have h1 := hmin z hzS hne
        have h2 := hA y hy
        linarith
      have hyz : y ≠ z := by
        rintro rfl
        linarith
      have hz' : ∀ w ∈ S, g z ≤ g w := by rw [hgz]; exact hA
      rw [lx_sort_decomp S g hzS hz', lx_sort_decomp S f hzS hz, hgz]
      exact List.Lex.cons (ih (S.erase z) (Finset.erase_ssubset hzS)
        (Finset.mem_erase.2 ⟨hyz, hy⟩)
        (fun w hw hne => hmin w (Finset.mem_of_mem_erase hw) hne))
lemma lx_neg_rev (M : Multiset ℝ) :
    (M.map (fun t => -t)).sort (· ≤ ·) = ((M.sort (· ≤ ·)).reverse).map (fun t => -t) := by
  symm
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · rw [List.pairwise_map, List.pairwise_reverse]
    refine (Multiset.pairwise_sort M (· ≤ ·)).imp ?_
    intro a b h; linarith
  · exact Multiset.pairwise_sort _ _
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Multiset.coe_reverse,
      Multiset.sort_eq]
lemma lx_lex_neg : ∀ (l1 l2 : List ℝ), l1.length = l2.length →
    List.Lex (· < ·) (l1.map (fun t => -t)) (l2.map (fun t => -t)) → List.Lex (· < ·) l2 l1
  | [], [], _, h => by simp at h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: l1, b :: l2, hl, h => by
    simp only [List.map_cons] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    generalize hA : -a = A at h
    generalize hB : -b = B at h
    generalize hL1 : l1.map (fun t => -t) = L1 at h
    generalize hL2 : l2.map (fun t => -t) = L2 at h
    cases h with
    | cons h' =>
      have hab : b = a := by linarith
      subst hab hL1 hL2
      exact List.Lex.cons (lx_lex_neg l1 l2 hl h')
    | rel h' =>
      exact List.Lex.rel (by linarith)
lemma lx_settled_of_halted {s : AlgState U V} (hh : Halted s) (z : U ⊕ V) : Settled s z := by
  unfold Halted Running at hh
  unfold Settled
  cases h : s.status z with
  | bin => exact absurd ⟨z, Or.inl h⟩ hh
  | active => exact absurd ⟨z, Or.inr h⟩ hh
  | frozen => exact Or.inl rfl
  | fullyRepaired => exact Or.inr rfl
lemma lx_ess_of_ne {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {p q : Payoff U V} (hp : p ∈ core a)
    (hq : q ∈ core a) {y : U ⊕ V} (hne : profit q y ≠ profit p y) : IsEssential a y := by
  by_contra h
  exact hne (by rw [zero_of_not_essential ha hq h, zero_of_not_essential ha hp h])
theorem leximin_of_halted {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V}
    (hI : Inv .up a s) (hh : Halted s) : IsLeximinCore a s.pay := by
  classical
  refine ⟨hI.core, fun q hq => ?_⟩
  by_cases hall : ∀ x, IsEssential a x → profit q x = profit s.pay x
  · have : essentialProfitsAsc a s.pay = essentialProfitsAsc a q := by
      unfold essentialProfitsAsc
      congr 1
      apply Multiset.map_congr rfl
      intro x hx
      simp only [Finset.mem_val, Finset.mem_filter] at hx
      exact (hall x hx.2).symm
    rw [this]
    intro h
    exact (Std.Asymm.asymm _ _ h) h
  · push Not at hall
    obtain ⟨x, -, hx⟩ := hall
    obtain ⟨y, -, hlt, -, hmin⟩ :=
      cert_min ha hI hq (lx_settled_of_halted hh x) hx
    simp only [Dir.sgn, one_mul] at hlt hmin
    have hL : List.Lex (· < ·) (essentialProfitsAsc a q) (essentialProfitsAsc a s.pay) := by
      unfold essentialProfitsAsc
      apply lx_sort_lex _ (profit s.pay) (profit q) (y := y)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lx_ess_of_ne ha hI.core hq (by linarith : profit q y ≠ profit s.pay y)
      · linarith
      · intro z _ hz
        exact hmin z (lx_settled_of_halted hh z) hz
    intro h
    exact (Std.Asymm.asymm _ _ h) hL
theorem leximax_of_halted {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V}
    (hI : Inv .down a s) (hh : Halted s) : IsLeximaxCore a s.pay := by
  classical
  refine ⟨hI.core, fun q hq => ?_⟩
  by_cases hall : ∀ x, IsEssential a x → profit q x = profit s.pay x
  · have : essentialProfitsDesc a s.pay = essentialProfitsDesc a q := by
      unfold essentialProfitsDesc essentialProfitsAsc
      congr 2
      apply Multiset.map_congr rfl
      intro x hx
      simp only [Finset.mem_val, Finset.mem_filter] at hx
      exact (hall x hx.2).symm
    rw [this]
    intro h
    exact (Std.Asymm.asymm _ _ h) h
  · push Not at hall
    obtain ⟨x, -, hx⟩ := hall
    obtain ⟨y, -, hlt, -, hmin⟩ :=
      cert_min ha hI hq (lx_settled_of_halted hh x) hx
    simp only [Dir.sgn, neg_mul, one_mul, neg_lt_zero, neg_le_neg_iff] at hlt hmin
    set S := Finset.univ.filter (fun q : U ⊕ V => IsEssential a q) with hS
    have hL0 : List.Lex (· < ·) ((S.val.map (fun z => -profit q z)).sort (· ≤ ·))
        ((S.val.map (fun z => -profit s.pay z)).sort (· ≤ ·)) := by
      apply lx_sort_lex S (fun z => -profit s.pay z) (fun z => -profit q z) (y := y)
      · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lx_ess_of_ne ha hI.core hq (by linarith : profit q y ≠ profit s.pay y)
      · linarith
      · intro z _ hz
        have : profit q z ≠ profit s.pay z := fun h => hz (by rw [h])
        have := hmin z (lx_settled_of_halted hh z) this
        linarith
    have e1 : ∀ p : Payoff U V, (S.val.map (fun z => -profit p z)).sort (· ≤ ·) =
        (essentialProfitsDesc a p).map (fun t => -t) := by
      intro p
      unfold essentialProfitsDesc essentialProfitsAsc
      rw [← lx_neg_rev, Multiset.map_map]
      rfl
    rw [e1, e1] at hL0
    have hlen : (essentialProfitsDesc a q).length = (essentialProfitsDesc a s.pay).length := by
      simp [essentialProfitsDesc, essentialProfitsAsc, Multiset.length_sort]
    have hL := lx_lex_neg _ _ hlen hL0
    intro h
    exact (Std.Asymm.asymm _ _ h) hL
end FCV2
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations Filter Topology
namespace FCI9
variable {U V : Type*} [Fintype U] [Fintype V]
lemma tm_inv_step {d : Dir} {a : U → V → ℝ} {stop : AlgState U V → Prop} {s s' : AlgState U V}
    (hI : Inv a s) (h : Step_v2 d a stop s s') : Inv a s' := by
  cases h with
  | activate x _ _ => exact inv_activate hI x
  | repaired x _ _ _ =>
    unfold finishRepaired
    exact inv_settle hI s rfl rfl (subset_refl _) (s.comp x) _ .fullyRepaired (by decide) (by decide)
      (comp_closed s.T x) (fun e he hn => absurd he hn) (minSubtree_cases a _ _ _)
  | legitimate e z z' _ hl =>
    obtain ⟨⟨hor, -, -, -, -, hz, -, -, -⟩, -⟩ := hl
    classical
    unfold processEdge
    dsimp only
    rcases hst : s.status z' with _ | _ | _ | _ <;> (try rw [hst]) <;> dsimp only
    · apply inv_merge hI
      · rfl
      · rfl
      · exact Finset.subset_insert _ _
      · exact hz
      · exact endpoint_in_comp hor
    all_goals
      apply inv_settle hI
      · rfl
      · rfl
      · exact Finset.subset_insert _ _
      · decide
      · decide
      · exact comp_closed _ z
      · exact endpoint_in_comp hor
      · exact minSubtree_cases a _ _ _
  | advance δ _ _ _ _ _ _ => exact hI
lemma tm_inv_floor {a : U → V → ℝ} {s : AlgState U V} (hI : Inv a s) (z : U ⊕ V) :
    Inv a (freezeAtFloor a s z) := by
  unfold freezeAtFloor
  dsimp only
  exact inv_settle hI s rfl rfl (subset_refl _) (s.comp z) _ .frozen (by decide) (by decide)
    (comp_closed s.T z) (fun e he hn => absurd he hn) (minSubtree_cases a _ _ _)
lemma tm_step_measure {d : Dir} {a : U → V → ℝ} {stop : AlgState U V → Prop} {s s' : AlgState U V}
    (hI : Inv a s) (h : Step_v2 d a stop s s') :
    (s'.status = s.status ∧ ¬ AnyEvent_v2 d a s ∧ ¬ stop s ∧ (AnyEvent_v2 d a s' ∨ stop s')) ∨
      Phi s' < Phi s := by
  classical
  cases h with
  | activate x hx _ =>
    right
    apply Phi_lt_of_bin
    · apply numSettled_eq
      intro y
      by_cases hy : y ∈ s.comp x
      · rw [Settled, Settled, activate_status_in hy, comp_status hI hy, hx]
        simp
      · rw [Settled, Settled, activate_status_out hy]
    · apply numBin_lt
      · intro y hy
        by_cases hyc : y ∈ s.comp x
        · rw [activate_status_in hyc] at hy; cases hy
        · rwa [activate_status_out hyc] at hy
      · exact ⟨x, hx, by rw [activate_status_in (mem_comp_self _ _)]; decide⟩
  | repaired x _ hx _ =>
    right
    apply Phi_lt_of_settle
    unfold finishRepaired
    apply settle_numSettled s rfl _ _ _ (Or.inr rfl)
    · intro y hy _
      exact settled_of_status (Or.inl (by rw [comp_status hI hy, hx]))
    · obtain ⟨r, hr, hreach⟩ := hI.2.2 x hx
      refine ⟨r, ?_, settled_of_status (Or.inl ?_)⟩
      · unfold minSub1
        apply minSubtree_req
        exact Or.inl ⟨hreach, hr⟩
      · rw [comp_status hI (show r ∈ s.comp x from hreach), hx]
  | legitimate e z z' _ hl =>
    right
    obtain ⟨⟨hor, -, -, -, -, hz, -, -, -⟩, -⟩ := hl
    have hz'R : ∀ T : Finset (U × V), z' ∈ compOf (insert e T) z := by
      intro T
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact reach_of_mem (Finset.mem_insert_self e T)
      · exact (reach_of_mem (Finset.mem_insert_self e T)).symm
    have hR : ∀ y, y ∈ compOf (insert e s.T) z → s.status y = s.status z ∨ s.status y = s.status z' := by
      intro y hy
      rcases reach_insert hor hy with h | h
      · exact Or.inl (comp_status hI h)
      · exact Or.inr (comp_status hI h)
    unfold processEdge
    dsimp only
    rcases hst : s.status z' with _ | _ | _ | _ <;> (try rw [hst]) <;> dsimp only
    ·
      apply Phi_lt_of_bin
      · apply numSettled_eq
        intro y
        by_cases hy : y ∈ compOf (insert e s.T) z
        · rw [Settled, Settled, cleanup_status, setStatus_in hy]
          have : ¬ Settled s y := by
            apply settled_of_status
            rcases hR y hy with h | h
            · exact Or.inl (h.trans hz)
            · exact Or.inr (h.trans hst)
          unfold Settled at this
          simp only [this, iff_false]
          decide
        · rw [Settled, Settled, cleanup_status, setStatus_out hy]
      · apply numBin_lt
        · intro y hy
          rw [cleanup_status] at hy
          by_cases hyc : y ∈ compOf (insert e s.T) z
          · rw [setStatus_in hyc] at hy; cases hy
          · rwa [setStatus_out hyc] at hy
        · exact ⟨z', hst, by rw [cleanup_status, setStatus_in (hz'R s.T)]; decide⟩
    all_goals
      apply Phi_lt_of_settle
      refine settle_numSettled (a := a) _ ?_ _ _ _ ?_ ?_ ?_
      · rfl
      · first | exact Or.inl rfl | exact Or.inr rfl
      · intro y hy hyX
        rcases hR y hy with h | h
        · exact settled_of_status (Or.inl (h.trans hz))
        · first
          | exact settled_of_status (Or.inl (h.trans hst))
          | (exfalso; apply hyX; apply minSubtree_req
             rcases reach_insert hor hy with h' | h'
             · exfalso
               have := comp_status hI h'
               rw [this, hz] at h; rw [hst] at h; cases h
             · simp only [Set.mem_union]; left; left; exact h')
      · refine ⟨z, ?_, settled_of_status (Or.inl hz)⟩
        apply minSubtree_req
        simp only [Set.mem_union]
        first
        | (left; left; right; exact SimpleGraph.Reachable.refl _)
        | (right; exact SimpleGraph.Reachable.refl _)
  | advance δ _ hno hstop _ _ hend =>
    left
    exact ⟨rfl, hno, hstop, hend⟩
lemma tm_floor_measure {a : U → V → ℝ} {s : AlgState U V} (hI : Inv a s) {z : U ⊕ V}
    (hz : ZeroFloor a s z) : Phi (freezeAtFloor a s z) < Phi s := by
  apply Phi_lt_of_settle
  unfold freezeAtFloor
  dsimp only
  apply settle_numSettled (a := a) s rfl _ _ _ (Or.inl rfl)
  · intro y hy _
    exact settled_of_status (Or.inl (by rw [comp_status hI hy, hz.1]))
  · refine ⟨z, ?_, settled_of_status (Or.inl hz.1)⟩
    apply minSubtree_req
    exact Or.inr (SimpleGraph.Reachable.refl _)
noncomputable def tm_Psi (d : Dir) (a : U → V → ℝ) (stop : AlgState U V → Prop)
    (s : AlgState U V) : ℕ :=
  open Classical in 2 * Phi s + (if AnyEvent_v2 d a s ∨ stop s then 0 else 1)
lemma tm_Psi_lt {d : Dir} {a : U → V → ℝ} {stop : AlgState U V → Prop} {s s' : AlgState U V}
    (hI : Inv a s) (h : Step_v2 d a stop s s') : tm_Psi d a stop s' < tm_Psi d a stop s := by
  classical
  rcases tm_step_measure hI h with ⟨hst, hno, hns, hend⟩ | hlt
  · unfold tm_Psi
    rw [Phi_congr hst, if_pos hend, if_neg (not_or.2 ⟨hno, hns⟩)]
    omega
  · unfold tm_Psi
    split_ifs <;> omega
lemma tm_Psi_lt_of_Phi {d : Dir} {a : U → V → ℝ} {stop : AlgState U V → Prop}
    {s s' : AlgState U V} (h : Phi s' < Phi s) : tm_Psi d a stop s' < tm_Psi d a stop s := by
  classical
  unfold tm_Psi
  split_ifs <;> omega
lemma tm_Psi_le (d : Dir) (a : U → V → ℝ) (stop : AlgState U V → Prop) (s : AlgState U V) :
    tm_Psi d a stop s ≤
      2 * ((Fintype.card (U ⊕ V) + 1) * Fintype.card (U ⊕ V) + Fintype.card (U ⊕ V)) + 1 := by
  classical
  unfold tm_Psi Phi
  have h1 := numBin_le s
  have h2 : Fintype.card (U ⊕ V) - numSettled s ≤ Fintype.card (U ⊕ V) := Nat.sub_le _ _
  have h3 := Nat.mul_le_mul_left (Fintype.card (U ⊕ V) + 1) h2
  split_ifs <;> omega
lemma tm_run_bound {S : Type*} (R : S → S → Prop) (I : S → Prop) (μ : S → ℕ)
    (hI : ∀ s s', I s → R s s' → I s') (hμ : ∀ s s', I s → R s s' → μ s' < μ s)
    (f : ℕ → S) (k : ℕ) (h0 : I (f 0)) (hstep : ∀ t < k, R (f t) (f (t + 1))) :
    k ≤ μ (f 0) := by
  have key : ∀ t ≤ k, I (f t) ∧ μ (f t) + t ≤ μ (f 0) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨h0, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨hI', hP⟩ := ih (by omega)
      have hs := hstep t (by omega)
      exact ⟨hI _ _ hI' hs, by have := hμ _ _ hI' hs; omega⟩
  have := (key k le_rfl).2
  omega
lemma tm_no_inf {S : Type*} (R : S → S → Prop) (I : S → Prop) (μ : S → ℕ)
    (hI : ∀ s s', I s → R s s' → I s') (hμ : ∀ s s', I s → R s s' → μ s' < μ s)
    (s0 : S) (h0 : I s0) : ¬ ∃ f : ℕ → S, f 0 = s0 ∧ ∀ n, R (f n) (f (n + 1)) := by
  rintro ⟨f, hf0, hf⟩
  have := tm_run_bound R I μ hI hμ f (μ s0 + 1) (hf0 ▸ h0) (fun t _ => hf t)
  rw [hf0] at this
  omega
lemma tm_leximax_inv {a : U → V → ℝ} {s s' : AlgState U V} (hI : Inv a s)
    (h : LeximaxStep_v2 a s s') : Inv a s' := by
  cases h with
  | alg _ h => exact tm_inv_step hI h
  | floor z _ _ => exact tm_inv_floor hI z
lemma tm_leximax_lt {a : U → V → ℝ} {s s' : AlgState U V} (hI : Inv a s)
    (h : LeximaxStep_v2 a s s') :
    tm_Psi .down a (fun t => ∃ z, ZeroFloor a t z) s' <
      tm_Psi .down a (fun t => ∃ z, ZeroFloor a t z) s := by
  cases h with
  | alg _ h => exact tm_Psi_lt hI h
  | floor z _ hz => exact tm_Psi_lt_of_Phi (tm_floor_measure hI hz)
noncomputable def tm_msμ (a : U → V → ℝ) (σ : MSState U V) : ℕ :=
  match σ.phase with
  | .one => 2 * ((Fintype.card (U ⊕ V) + 1) * Fintype.card (U ⊕ V) + Fintype.card (U ⊕ V)) + 3 +
      tm_Psi .up a (fun _ => False) σ.state
  | .two α => 1 + tm_Psi .down a (FloorHit a α) σ.state
  | .done => 0
lemma tm_ms_inv {a : U → V → ℝ} {σ σ' : MSState U V} (hI : Inv a σ.state)
    (h : MinSpreadStep_v2 a σ σ') : Inv a σ'.state := by
  cases h with
  | phase1 s s' h _ => exact tm_inv_step hI h
  | phase1End s s' t α _ _ _ ht _ => exact inv_initial ht
  | phase1Halt s t α _ _ ht _ => exact inv_initial ht
  | phase2 α s s' h _ => exact tm_inv_step hI h
  | case2 α s s' h _ => exact tm_inv_step hI h
  | case1 α s _ _ => exact hI
  | halt2 α s _ => exact hI
lemma tm_ms_lt {a : U → V → ℝ} {σ σ' : MSState U V} (hI : Inv a σ.state)
    (h : MinSpreadStep_v2 a σ σ') : tm_msμ a σ' < tm_msμ a σ := by
  cases h with
  | phase1 s s' h _ =>
    simp only [tm_msμ]
    have := tm_Psi_lt hI h
    dsimp only at this ⊢
    omega
  | phase1End s s' t α _ _ _ _ _ =>
    simp only [tm_msμ]
    have := tm_Psi_le .down a (FloorHit a α) t
    omega
  | phase1Halt s t α _ _ _ _ =>
    simp only [tm_msμ]
    have := tm_Psi_le .down a (FloorHit a α) t
    omega
  | phase2 α s s' h _ =>
    simp only [tm_msμ]
    have := tm_Psi_lt hI h
    dsimp only at this ⊢
    omega
  | case2 α s s' _ _ => simp only [tm_msμ]; omega
  | case1 α s _ _ => simp only [tm_msμ]; omega
  | halt2 α s _ => simp only [tm_msμ]; omega
lemma tm_cost_bound {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s0 : AlgState U V} (k : ℕ)
    (h0 : IsInitial .down a s0)
    (hk : k ≤ 2 * ((Fintype.card (U ⊕ V) + 1) * Fintype.card (U ⊕ V) + Fintype.card (U ⊕ V)) + 1) :
    runCost a k ≤ 18 * numEdges a * numVertices U V ^ 3 := by
  have hm := numEdges_pos ha h0
  have hc := numCovered_le a
  have hN : Fintype.card (U ⊕ V) = numVertices U V := by
    unfold numVertices; exact Fintype.card_sum
  rw [hN] at hk
  set n := numVertices U V
  set m := numEdges a
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    have : m = 0 := by
      have h1 : Fintype.card U = 0 := by unfold n numVertices at this; omega
      unfold m numEdges
      apply Finset.card_eq_zero.2
      apply Finset.eq_empty_of_forall_notMem
      intro e
      exact (Fintype.card_eq_zero_iff.1 h1).elim e.1
    omega
  unfold runCost classificationCost
  have hk' : k ≤ 2 * n ^ 2 + 4 * n + 1 := by nlinarith
  have e1 : (2 * m + numCoveredVertices a) * n ^ 3 ≤ 4 * m * n ^ 3 := by
    have : 2 * m + numCoveredVertices a ≤ 4 * m := by omega
    calc (2 * m + numCoveredVertices a) * n ^ 3 ≤ (4 * m) * n ^ 3 := Nat.mul_le_mul_right _ this
      _ = 4 * m * n ^ 3 := by ring
  have e2 : k * (m + n) ≤ (2 * n ^ 2 + 4 * n + 1) * (m + n) := Nat.mul_le_mul_right _ hk'
  have hn3 : n ≤ n ^ 3 := by nlinarith [Nat.pow_le_pow_right hn (show 1 ≤ 3 by norm_num)]
  have e3 : (2 * n ^ 2 + 4 * n + 1) * (m + n) ≤ 14 * m * n ^ 3 := by
    have h1 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
    have h2 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    have h4 : n ^ 3 = n * n ^ 2 := by ring
    nlinarith [Nat.mul_le_mul_left m h1, Nat.mul_le_mul_left m h2, Nat.mul_le_mul_left m hn3,
      Nat.mul_le_mul_right (n ^ 3) hm]
  calc (2 * m + numCoveredVertices a) * n ^ 3 + k * (m + n) ≤ 4 * m * n ^ 3 + 14 * m * n ^ 3 :=
        add_le_add e1 (e2.trans e3)
    _ = 18 * m * n ^ 3 := by ring
def tm_Pat (a : U → V → ℝ) (p : Payoff U V) (c : ℝ) (p' : Payoff U V) (c' : ℝ) : Prop :=
  PatEq a p c p' c' ∧ ∀ x, (profit p x ≤ 0 ↔ profit p' x ≤ 0)
lemma tm_rate_congr {d : Dir} {a : U → V → ℝ} {s s' : AlgState U V} (hT : s'.T = s.T)
    (hst : s'.status = s.status) (h : PatEq a s.pay s.clock s'.pay s'.clock) (x : U ⊕ V) :
    rate d a s' x = rate d a s x := by
  have hc : s'.comp = s.comp := by funext x; simp [AlgState.comp, hT]
  have he : ∀ (C : Set (U ⊕ V)) (σ : Side),
      ExtremeOnlyOn d a s'.pay C σ ↔ ExtremeOnlyOn d a s.pay C σ := by
    intro C σ; unfold ExtremeOnlyOn; rw [h.extremeOn, h.extremeOn]
  unfold rate
  rw [hst, hc]
  by_cases hA : s.status x = .active ∧ IsEssential a x
  · rw [if_pos hA, if_pos hA]
    by_cases hB : ExtremeOnlyOn d a s.pay (s.comp x) (sideOf x)
    · rw [if_pos ((he _ _).2 hB), if_pos hB]
    · rw [if_neg (fun h => hB ((he _ _).1 h)), if_neg hB]
      by_cases hC : ExtremeOnlyOn d a s.pay (s.comp x) (sideOf x).opp
      · rw [if_pos ((he _ _).2 hC), if_pos hC]
      · rw [if_neg (fun h => hC ((he _ _).1 h)), if_neg hC]
  · rw [if_neg hA, if_neg hA]
lemma tm_anyEvent_congr {d : Dir} {a : U → V → ℝ} {s s' : AlgState U V} (hT : s'.T = s.T)
    (hst : s'.status = s.status) (h : PatEq a s.pay s.clock s'.pay s'.clock) :
    AnyEvent_v2 d a s' ↔ AnyEvent_v2 d a s := by
  have hc : s'.comp = s.comp := by funext x; simp [AlgState.comp, hT]
  unfold AnyEvent_v2 BinReady SomeFullyRepaired IsLegitimate_v2 IsLegitimate IsFullyRepaired
    ExtremeOnlyOn
  simp only [hc, hst, hT, h.extremeClock, h.extremeOn, h.fair]
lemma tm_floor_congr {a : U → V → ℝ} {s s' : AlgState U V} (hT : s'.T = s.T)
    (hst : s'.status = s.status) (h : tm_Pat a s.pay s.clock s'.pay s'.clock) :
    (∃ z, ZeroFloor a s' z) ↔ (∃ z, ZeroFloor a s z) := by
  have hr := tm_rate_congr (d := .down) hT hst h.1
  constructor
  · rintro ⟨z, h1, h2, h3, h4⟩
    exact ⟨z, hst ▸ h1, h2, hr z ▸ h3, (h.2 z).2 h4⟩
  · rintro ⟨z, h1, h2, h3, h4⟩
    exact ⟨z, by rw [hst]; exact h1, h2, by rw [hr z]; exact h3, (h.2 z).1 h4⟩
lemma tm_profit_adv (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (δ : ℝ) (x : U ⊕ V) :
    profit (advanceBy d a s δ).pay x = profit s.pay x + rate d a s x * δ :=
  val_adv d a s δ (some x)
lemma tm_breakpoint {a : U → V → ℝ} {s : AlgState U V} {δ : ℝ} (hδ : 0 < δ)
    (hmid : ∀ δ' ∈ Set.Ioo 0 δ, ¬ AnyEvent_v2 .down a (advanceBy .down a s δ') ∧
      ¬ ∃ z, ZeroFloor a (advanceBy .down a s δ') z)
    (hend : AnyEvent_v2 .down a (advanceBy .down a s δ) ∨
      ∃ z, ZeroFloor a (advanceBy .down a s δ) z) :
    (∃ o1 o2, rr .down a s o1 ≠ rr .down a s o2 ∧
      val s.pay s.clock o1 + rr .down a s o1 * δ = val s.pay s.clock o2 + rr .down a s o2 * δ) ∨
    (∃ i j, rate .down a s (Sum.inl i) + rate .down a s (Sum.inr j) ≠ 0 ∧
      (s.pay.1 i + s.pay.2 j) + (rate .down a s (Sum.inl i) + rate .down a s (Sum.inr j)) * δ =
        a i j + 0 * δ) ∨
    (∃ x, rate .down a s x ≠ 0 ∧ profit s.pay x + rate .down a s x * δ = 0 + 0 * δ) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  set d : Dir := .down
  have A : ∀ o1 o2, ∀ᶠ t in 𝓝 δ,
      (val (advanceBy d a s δ).pay (advanceBy d a s δ).clock o1 ≤
          val (advanceBy d a s δ).pay (advanceBy d a s δ).clock o2 ↔
        val (advanceBy d a s t).pay (advanceBy d a s t).clock o1 ≤
          val (advanceBy d a s t).pay (advanceBy d a s t).clock o2) := by
    intro o1 o2
    simp only [val_adv]
    have := ev_affine (val s.pay s.clock o1) (rr d a s o1) (val s.pay s.clock o2) (rr d a s o2) δ
      (by
        by_cases h : rr d a s o1 = rr d a s o2
        · exact Or.inl h
        · exact Or.inr (h1 _ _ h))
    exact this.mono fun t ht => ht.1
  have B : ∀ e : U × V, ∀ᶠ t in 𝓝 δ,
      (IsFairlyPaid a (advanceBy d a s δ).pay e ↔ IsFairlyPaid a (advanceBy d a s t).pay e) := by
    rintro ⟨i, j⟩
    have := ev_affine (s.pay.1 i + s.pay.2 j) (rate d a s (Sum.inl i) + rate d a s (Sum.inr j))
      (a i j) 0 δ
      (by
        by_cases h : rate d a s (Sum.inl i) + rate d a s (Sum.inr j) = 0
        · exact Or.inl h
        · exact Or.inr (h2 _ _ h))
    refine this.mono fun t ht => ?_
    have e1 : ∀ u, IsFairlyPaid a (advanceBy d a s u).pay (i, j) ↔
        (s.pay.1 i + s.pay.2 j) + (rate d a s (Sum.inl i) + rate d a s (Sum.inr j)) * u =
          a i j + 0 * u := by
      intro u
      unfold IsFairlyPaid advanceBy
      dsimp only
      constructor <;> intro h <;> linarith
    rw [e1, e1]; exact ht.2
  have C : ∀ x : U ⊕ V, ∀ᶠ t in 𝓝 δ,
      (profit (advanceBy d a s δ).pay x ≤ 0 ↔ profit (advanceBy d a s t).pay x ≤ 0) := by
    intro x
    have := ev_affine (profit s.pay x) (rate d a s x) 0 0 δ
      (by
        by_cases h : rate d a s x = 0
        · exact Or.inl h
        · exact Or.inr (h3 _ h))
    refine this.mono fun t ht => ?_
    rw [tm_profit_adv, tm_profit_adv]
    have := ht.1
    simp only [zero_mul, add_zero] at this
    exact this
  have hev : ∀ᶠ t in 𝓝 δ, tm_Pat a (advanceBy d a s δ).pay (advanceBy d a s δ).clock
      (advanceBy d a s t).pay (advanceBy d a s t).clock := by
    have hA := Filter.eventually_all.2 fun o1 => Filter.eventually_all.2 (A o1)
    have hB := Filter.eventually_all.2 B
    have hC := Filter.eventually_all.2 C
    filter_upwards [hA, hB, hC] with t ht1 ht2 ht3
    exact ⟨⟨ht1, ht2⟩, ht3⟩
  have hev' : ∀ᶠ t in 𝓝[<] δ, tm_Pat a (advanceBy d a s δ).pay (advanceBy d a s δ).clock
      (advanceBy d a s t).pay (advanceBy d a s t).clock ∧ t ∈ Set.Ioo 0 δ :=
    (hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hδ)
  obtain ⟨t, hP, ht⟩ := hev'.exists
  rcases hend with hend | hend
  · exact (hmid t ht).1 ((tm_anyEvent_congr (s := advanceBy d a s δ) (s' := advanceBy d a s t)
      rfl rfl hP.1).2 hend)
  · exact (hmid t ht).2 ((tm_floor_congr (s := advanceBy d a s δ) (s' := advanceBy d a s t)
      rfl rfl hP).2 hend)
lemma tm_step_grid {a : U → V → ℝ} {s s' : AlgState U V}
    (hstep : LeximaxStep_v2 a s s') {D : ℕ} {M : ℝ} (hD : (D : ℝ) ≠ 0)
    (ha : ∀ i j, Grid D M (a i j)) (hs : ∀ o, Grid D M (val s.pay s.clock o)) :
    ∀ o, Grid (D * 2) (4 * M) (val s'.pay s'.clock o) := by
  cases hstep with
  | floor z _ _ => exact fun o => (hs o).dbl
  | alg _ h =>
  cases h with
  | activate x hx hm => exact fun o => (hs o).dbl
  | repaired x _ hx hf => exact fun o => (hs o).dbl
  | legitimate e z z' _ h =>
    have hp : (processEdge a s e z z').pay = s.pay ∧ (processEdge a s e z z').clock = s.clock := by
      unfold processEdge; dsimp only; split <;> exact ⟨rfl, rfl⟩
    rw [hp.1, hp.2]; exact fun o => (hs o).dbl
  | advance δ hrun hno hstop hδ hmid hend =>
    have hM : 0 ≤ M := (abs_nonneg _).trans (hs none).choose_spec.2
    have hδg : Grid (D * 2) (3 * M) δ := by
      rcases tm_breakpoint hδ hmid hend with ⟨o1, o2, hne, heq⟩ | ⟨i, j, hne, heq⟩ | ⟨x, hne, heq⟩
      · obtain ⟨z1, hz1, hz1b⟩ := rr_int .down a s o1
        obtain ⟨z2, hz2, hz2b⟩ := rr_int .down a s o2
        obtain ⟨N1, h1, hb1⟩ := hs o1
        obtain ⟨N2, h2, hb2⟩ := hs o2
        refine delta_grid (K := N2 - N1) (β := z1 - z2) hD ?_ ?_ ?_ ?_
        · intro h0; apply hne; rw [hz1, hz2]; congr 1; omega
        · rw [abs_le] at hz1b hz2b ⊢; constructor <;> omega
        · push_cast; rw [sub_div, ← h1, ← h2, ← hz1, ← hz2]; linarith
        · push_cast; rw [sub_div, ← h1, ← h2]
          calc |val s.pay s.clock o2 - val s.pay s.clock o1|
              ≤ |val s.pay s.clock o2| + |val s.pay s.clock o1| := abs_sub _ _
            _ ≤ 3 * M := by linarith
      · obtain ⟨z1, hz1, hz1b⟩ := rate_int .down a s (Sum.inl i)
        obtain ⟨z2, hz2, hz2b⟩ := rate_int .down a s (Sum.inr j)
        obtain ⟨N1, h1, hb1⟩ := hs (some (Sum.inl i))
        obtain ⟨N2, h2, hb2⟩ := hs (some (Sum.inr j))
        obtain ⟨N3, h3, hb3⟩ := ha i j
        simp only [val, profit, Sum.elim_inl, Sum.elim_inr] at h1 h2 hb1 hb2
        refine delta_grid (K := N3 - N1 - N2) (β := z1 + z2) hD ?_ ?_ ?_ ?_
        · intro h0; apply hne; rw [hz1, hz2]; push_cast; exact_mod_cast h0
        · rw [abs_le] at hz1b hz2b ⊢; constructor <;> omega
        · push_cast; rw [sub_div, sub_div, ← h1, ← h2, ← h3, ← hz1, ← hz2]; linarith
        · push_cast; rw [sub_div, sub_div, ← h1, ← h2, ← h3]
          calc |a i j - s.pay.1 i - s.pay.2 j| ≤ |a i j| + |s.pay.1 i| + |s.pay.2 j| := by
                have := abs_sub (a i j - s.pay.1 i) (s.pay.2 j)
                have := abs_sub (a i j) (s.pay.1 i)
                linarith
            _ ≤ 3 * M := by linarith
      · obtain ⟨z1, hz1, hz1b⟩ := rate_int .down a s x
        obtain ⟨N1, h1, hb1⟩ := hs (some x)
        simp only [val] at h1 hb1
        refine delta_grid (K := -N1) (β := z1) hD ?_ ?_ ?_ ?_
        · intro h0; apply hne; rw [hz1, h0]; simp
        · rw [abs_le] at hz1b ⊢; constructor <;> omega
        · push_cast; rw [neg_div, ← h1, ← hz1]; linarith
        · push_cast; rw [neg_div, abs_neg, ← h1]; linarith
    intro o
    rw [val_adv]
    exact grid_move hD (hs o) hδg (rr_int .down a s o)
lemma tm_run_bits {a : U → V → ℝ} (f : ℕ → AlgState U V) (k : ℕ)
    (h0 : IsInitial .down a (f 0)) (hstep : ∀ t < k, LeximaxStep_v2 a (f t) (f (t + 1)))
    (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)) (haq : ∀ i j, a i j = (aq i j : ℝ))
    (hp0 : (f 0).pay = ((fun i => (p0.1 i : ℝ)), (fun j => (p0.2 j : ℝ)))) :
    ∀ t ≤ k, ∀ o, ∃ q : ℚ, val (f t).pay (f t).clock o = q ∧
      bitSize q ≤ 3 * inputBitSize aq p0 + 4 * t + 2 := by
  set L := inputBitSize aq p0
  set D0 := (∏ i, ∏ j, (aq i j).den) * (∏ i, (p0.1 i).den) * (∏ j, (p0.2 j).den) with hD0
  have hD0pos : 0 < D0 := by
    apply Nat.mul_pos (Nat.mul_pos _ _) _
    · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (aq i j).den_pos
    · exact Finset.prod_pos fun i _ => (p0.1 i).den_pos
    · exact Finset.prod_pos fun j _ => (p0.2 j).den_pos
  have hD0L : D0 ≤ 2 ^ L := by
    have e1 : ∏ i, ∏ j, (aq i j).den ≤ 2 ^ ∑ i, ∑ j, bitSize (aq i j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod' fun i _ => prod_den_le (aq i)
    have e2 := prod_den_le p0.1
    have e3 := prod_den_le p0.2
    calc D0 ≤ 2 ^ (∑ i, ∑ j, bitSize (aq i j)) * 2 ^ (∑ i, bitSize (p0.1 i)) *
          2 ^ (∑ j, bitSize (p0.2 j)) := Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3
      _ = 2 ^ (∑ i, ∑ j, bitSize (aq i j) + ∑ i, bitSize (p0.1 i) + ∑ j, bitSize (p0.2 j)) := by
          rw [pow_add, pow_add]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by unfold L inputBitSize; omega)
  have hD0r : ((D0 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hD0pos.ne'
  have ha : ∀ i j, Grid D0 (2 ^ L) (a i j) := by
    intro i j
    rw [haq]
    refine input_grid _ _ hD0pos ?_ _ ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((Finset.dvd_prod_of_mem (fun j => (aq i j).den) (mem_univ j)).trans
          (Finset.dvd_prod_of_mem (fun i => ∏ j, (aq i j).den) (mem_univ i))) _) _
    · have h1 : bitSize (aq i j) ≤ ∑ j, bitSize (aq i j) :=
        Finset.single_le_sum (f := fun j => bitSize (aq i j)) (fun _ _ => Nat.zero_le _) (mem_univ j)
      have h2 : ∑ j, bitSize (aq i j) ≤ ∑ i, ∑ j, bitSize (aq i j) :=
        Finset.single_le_sum (f := fun i => ∑ j, bitSize (aq i j)) (fun _ _ => Nat.zero_le _)
          (mem_univ i)
      unfold L inputBitSize; omega
  have hp : ∀ x, Grid D0 (2 ^ L) (profit (f 0).pay x) := by
    rintro (i | j)
    · show Grid D0 (2 ^ L) ((f 0).pay.1 i)
      rw [hp0]
      refine input_grid _ _ hD0pos ?_ _ ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun i => (p0.1 i).den) (mem_univ i)) _) _
      · have h1 : bitSize (p0.1 i) ≤ ∑ i, bitSize (p0.1 i) :=
          Finset.single_le_sum (f := fun i => bitSize (p0.1 i)) (fun _ _ => Nat.zero_le _)
            (mem_univ i)
        unfold L inputBitSize; omega
    · show Grid D0 (2 ^ L) ((f 0).pay.2 j)
      rw [hp0]
      refine input_grid _ _ hD0pos ?_ _ ?_
      · exact dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun j => (p0.2 j).den) (mem_univ j)) _
      · have h1 : bitSize (p0.2 j) ≤ ∑ j, bitSize (p0.2 j) :=
          Finset.single_le_sum (f := fun j => bitSize (p0.2 j)) (fun _ _ => Nat.zero_le _)
            (mem_univ j)
        unfold L inputBitSize; omega
  have hinit : ∀ o, Grid D0 (2 ^ L) (val (f 0).pay (f 0).clock o) := by
    rintro (_ | x)
    · obtain ⟨⟨x, -, -, hx⟩, -⟩ := h0.2.1
      show Grid D0 (2 ^ L) (f 0).clock
      rw [← hx]; exact hp x
    · exact hp x
  have key : ∀ t ≤ k, ∀ o, Grid (D0 * 2 ^ t) (2 ^ L * 4 ^ t) (val (f t).pay (f t).clock o) := by
    intro t
    induction t with
    | zero => intro _; simpa using hinit
    | succ t ih =>
      intro ht
      have hs := ih (by omega)
      have hD : ((D0 * 2 ^ t : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      have := tm_step_grid (hstep t (by omega)) hD (fun i j => (ha i j).pow t) hs
      rw [show D0 * 2 ^ (t + 1) = D0 * 2 ^ t * 2 by ring,
        show (2 : ℝ) ^ L * 4 ^ (t + 1) = 4 * (2 ^ L * 4 ^ t) by ring]
      exact this
  intro t ht o
  exact bitSize_of_grid (Nat.mul_pos hD0pos (by positivity)) (Nat.mul_le_mul_right _ hD0L)
    (key t ht o)
end FCI9
namespace FCV2
variable {U V : Type*} [Fintype U] [Fintype V]
theorem no_infinite_leximin {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s0 : AlgState U V}
    (h0 : IsInitial .up a s0) :
    ¬ ∃ f : ℕ → AlgState U V, f 0 = s0 ∧ ∀ n, LeximinStep_v2 a (f n) (f (n + 1)) :=
  FCI9.tm_no_inf (LeximinStep_v2 a) (FCI9.Inv a) (FCI9.tm_Psi .up a (fun _ => False))
    (fun _ _ hI h => FCI9.tm_inv_step hI h) (fun _ _ hI h => FCI9.tm_Psi_lt hI h) s0
    (FCI9.inv_initial h0)
theorem no_infinite_leximax {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s0 : AlgState U V}
    (h0 : IsInitial .down a s0) :
    ¬ ∃ f : ℕ → AlgState U V, f 0 = s0 ∧ ∀ n, LeximaxStep_v2 a (f n) (f (n + 1)) :=
  FCI9.tm_no_inf (LeximaxStep_v2 a) (FCI9.Inv a)
    (FCI9.tm_Psi .down a (fun t => ∃ z, ZeroFloor a t z))
    (fun _ _ hI h => FCI9.tm_leximax_inv hI h) (fun _ _ hI h => FCI9.tm_leximax_lt hI h) s0
    (FCI9.inv_initial h0)
theorem no_infinite_minspread {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {σ0 : MSState U V}
    (h0 : IsMSInitial a σ0) :
    ¬ ∃ f : ℕ → MSState U V, f 0 = σ0 ∧ ∀ n, MinSpreadStep_v2 a (f n) (f (n + 1)) :=
  FCI9.tm_no_inf (MinSpreadStep_v2 a) (fun σ => FCI9.Inv a σ.state) (FCI9.tm_msμ a)
    (fun _ _ hI h => FCI9.tm_ms_inv hI h) (fun _ _ hI h => FCI9.tm_ms_lt hI h) σ0
    (FCI9.inv_initial h0.2)
theorem leximax_complexity : ∃ C : ℕ, ∀ (U V : Type) [Fintype U] [Fintype V] (a : U → V → ℝ),
    (∀ i j, 0 ≤ a i j) → ∀ s0 : AlgState U V, IsInitial .down a s0 →
    ∀ (f : ℕ → AlgState U V) (k : ℕ), f 0 = s0 →
      (∀ t < k, LeximaxStep_v2 a (f t) (f (t + 1))) →
      runCost a k ≤ C * numEdges a * numVertices U V ^ 3 ∧
      ∀ (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)), (∀ i j, a i j = (aq i j : ℝ)) →
        s0.pay = ((fun i => (p0.1 i : ℝ)), (fun j => (p0.2 j : ℝ))) →
        ∀ t ≤ k,
          (∀ x, ∃ q : ℚ, profit (f t).pay x = (q : ℝ) ∧
            bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C) ∧
          ∃ q : ℚ, (f t).clock = (q : ℝ) ∧ bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C := by
  refine ⟨100, ?_⟩
  intro U V _ _ a ha s0 h0 f k hf0 hstep
  subst hf0
  have hk : k ≤ 2 * ((Fintype.card (U ⊕ V) + 1) * Fintype.card (U ⊕ V) +
      Fintype.card (U ⊕ V)) + 1 :=
    (FCI9.tm_run_bound (LeximaxStep_v2 a) (FCI9.Inv a)
      (FCI9.tm_Psi .down a (fun t => ∃ z, ZeroFloor a t z))
      (fun _ _ hI h => FCI9.tm_leximax_inv hI h) (fun _ _ hI h => FCI9.tm_leximax_lt hI h)
      f k (FCI9.inv_initial h0) hstep).trans (FCI9.tm_Psi_le _ _ _ _)
  refine ⟨(FCI9.tm_cost_bound ha k h0 hk).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))), ?_⟩
  intro aq p0 haq hp0 t ht
  have hN : Fintype.card (U ⊕ V) = numVertices U V := by
    unfold numVertices; exact Fintype.card_sum
  rw [hN] at hk
  set L := inputBitSize aq p0
  have hNL : numVertices U V ≤ L := by unfold L inputBitSize; omega
  have hbound : 3 * L + 4 * t + 2 ≤ 100 * (L + 1) ^ 100 := by
    have h1 : 3 * L + 4 * t + 2 ≤ 19 * (L + 1) ^ 2 := by
      have : t ≤ 2 * ((L + 1) * L + L) + 1 := by
        have := Nat.mul_le_mul hNL (Nat.add_le_add_right hNL 1)
        nlinarith
      nlinarith
    have h2 : (L + 1) ^ 2 ≤ (L + 1) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hb := FCI9.tm_run_bits f k h0 hstep aq p0 haq hp0 t ht
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨q, hq, hbq⟩ := hb (some x)
    exact ⟨q, hq, hbq.trans hbound⟩
  · obtain ⟨q, hq, hbq⟩ := hb none
    exact ⟨q, hq, hbq.trans hbound⟩
end FCV2
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations
namespace FCV2
variable {U V : Type*} [Fintype U] [Fintype V]
section steps
variable {d : Dir} {a : U → V → ℝ}
theorem inv_step (ha : ∀ i j, 0 ≤ a i j) (θ : Option ℝ)
    (hθ : d = .down → ∃ θ', θ = some θ' ∧ 0 ≤ θ') {s s' : AlgState U V} (hI : Inv d a s)
    (h : Step_v2 d a (stopOf d a θ) s s') : Inv d a s' := by
  cases h with
  | activate x hx hm => exact inv_activate ha hI hx hm
  | repaired x _ hx hf => exact inv_finishRepaired ha hI hx hf
  | legitimate e z z' hbin hl =>
    by_cases hz' : s.status z' = .bin
    · exact inv_processEdge_bin ha hI hbin hl hz'
    · exact inv_processEdge_settle ha hI hl hz'
  | advance δ hrun hno hstop hδ hmid _ => exact inv_advance ha θ hθ hI hrun hno hstop hδ hmid
lemma clock_processEdge (s : AlgState U V) (e : U × V) (z z' : U ⊕ V) :
    (processEdge a s e z z').clock = s.clock := by
  unfold processEdge; split <;> rfl
lemma pay_processEdge (s : AlgState U V) (e : U × V) (z z' : U ⊕ V) :
    (processEdge a s e z z').pay = s.pay := by
  unfold processEdge; split <;> rfl
lemma step_cases {stop : AlgState U V → Prop} {s s' : AlgState U V}
    (h : Step_v2 d a stop s s') :
    (s'.clock = s.clock ∧ s'.pay = s.pay) ∨
      (∃ δ, s' = advanceBy d a s δ ∧ Running s ∧ ¬ AnyEvent_v2 d a s ∧ ¬ stop s ∧ 0 < δ ∧
        (∀ δ' ∈ Set.Ioo 0 δ, ¬ AnyEvent_v2 d a (advanceBy d a s δ') ∧
          ¬ stop (advanceBy d a s δ'))) := by
  cases h with
  | activate x hx hm => exact Or.inl ⟨rfl, rfl⟩
  | repaired x _ hx hf => exact Or.inl ⟨rfl, rfl⟩
  | legitimate e z z' hbin hl => exact Or.inl ⟨clock_processEdge _ _ _ _, pay_processEdge _ _ _ _⟩
  | advance δ hrun hno hstop hδ hmid _ => exact Or.inr ⟨δ, rfl, hrun, hno, hstop, hδ, hmid⟩
lemma running_advance {s : AlgState U V} {δ : ℝ} (h : Running s) :
    Running (advanceBy d a s δ) := h
end steps
section alg1
variable {a : U → V → ℝ}
lemma not_up_eq_down : ¬ (Dir.up = Dir.down) := by decide
theorem inv_reach_up (ha : ∀ i j, 0 ≤ a i j) {s0 s : AlgState U V} (h0 : IsInitial .up a s0)
    (h : Relation.ReflTransGen (LeximinStep_v2 a) s0 s) : Inv .up a s := by
  induction h with
  | refl => exact inv_initial ha h0
  | tail _ hst ih =>
    exact inv_step ha none (fun h => absurd h not_up_eq_down) ih hst
lemma clock_le_of_running (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V} (hI : Inv .up a s)
    (hr : Running s) : s.clock ≤ maxEdgeWeight a / 2 := by
  obtain ⟨x, hx⟩ := hr
  have hfx : Fund a x := hI.fund_of_ne (by rcases hx with h | h <;> rw [h] <;> decide)
  obtain ⟨e, he, h1, h2⟩ := fund_edge ha hfx
  have hc1 := h0_sub_comp hI.t0 x h1
  have hc2 := h0_sub_comp hI.t0 x h2
  have hs1 := hI.status_comp hc1
  have hs2 := hI.status_comp hc2
  have l1 := hI.level (Sum.inl e.1) (by rw [hs1]; exact hx)
  have l2 := hI.level (Sum.inr e.2) (by rw [hs2]; exact hx)
  have ht := hI.tight e (hI.t0 he)
  have hM := le_maxEdgeWeight (a := a) e.1 e.2
  simp only [Dir.sgn, one_mul, profit, Sum.elim_inl, Sum.elim_inr] at l1 l2
  unfold IsFairlyPaid at ht
  linarith
lemma clock_reach (ha : ∀ i j, 0 ≤ a i j) {s0 s : AlgState U V} (h0 : IsInitial .up a s0)
    (h : Relation.ReflTransGen (LeximinStep_v2 a) s0 s) :
    s.clock = s0.clock ∨ s.clock ≤ maxEdgeWeight a / 2 := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c hb hst ih =>
    have hIc := inv_reach_up ha h0 (hb.tail hst)
    rcases step_cases hst with ⟨hc, -⟩ | ⟨δ, rfl, hrun, -⟩
    · rw [hc]; exact ih
    · exact Or.inr (clock_le_of_running ha hIc hrun)
lemma halted_of_stuck_up (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V} (hI : Inv .up a s)
    (hs : ¬ ∃ s', LeximinStep_v2 a s s') : Halted s := by
  intro hr
  by_cases hb : BinReady .up a s
  · obtain ⟨x, hx, hm⟩ := hb
    exact hs ⟨_, Step_v2.activate s x hx hm⟩
  by_cases hf : SomeFullyRepaired .up a s
  · obtain ⟨x, hx, hfr⟩ := hf
    exact hs ⟨_, Step_v2.repaired s x hb hx hfr⟩
  by_cases hl : ∃ e z z', IsLegitimate_v2 .up a s e z z'
  · obtain ⟨e, z, z', hl⟩ := hl
    exact hs ⟨_, Step_v2.legitimate s e z z' hb hl⟩
  have hno : ¬ AnyEvent_v2 .up a s := by
    rintro (h | h | h)
    · exact hb h
    · exact hf h
    · exact hl h
  obtain ⟨δ, hδ, hmid, hend⟩ := progress ha none hI hr hno (fun h => h)
  exact hs ⟨_, Step_v2.advance s δ hr hno (fun h => h) hδ hmid hend⟩
theorem thm8 (ha : ∀ i j, 0 ≤ a i j) (s0 : AlgState U V) (h0 : IsInitial .up a s0) :
    (¬ ∃ f : ℕ → AlgState U V, f 0 = s0 ∧ ∀ n, LeximinStep_v2 a (f n) (f (n + 1))) ∧
    (∀ s, Relation.ReflTransGen (LeximinStep_v2 a) s0 s →
      s.clock ≤ max s0.clock (maxEdgeWeight a / 2)) ∧
    ((∃ x, IsFundamentalComponent a (h0Component a x)) →
      ∀ s, Relation.ReflTransGen (LeximinStep_v2 a) s0 s → s.clock ≤ maxEdgeWeight a / 2) ∧
    (∀ s, Relation.ReflTransGen (LeximinStep_v2 a) s0 s → (¬ ∃ s', LeximinStep_v2 a s s') →
      Halted s ∧ IsLeximinCore a s.pay) := by
  refine ⟨no_infinite_leximin ha h0, ?_, ?_, ?_⟩
  · intro s hs
    rcases clock_reach ha h0 hs with h | h
    · rw [h]; exact le_max_left _ _
    · exact h.trans (le_max_right _ _)
  · rintro ⟨x, hx⟩ s hs
    rcases clock_reach ha h0 hs with h | h
    · rw [h]
      exact clock_le_of_running ha (inv_initial ha h0) ⟨x, Or.inl ((h0.2.2.2.2 x).1 hx)⟩
    · exact h
  · intro s hs hstuck
    have hI := inv_reach_up ha h0 hs
    have hh := halted_of_stuck_up ha hI hstuck
    exact ⟨hh, leximin_of_halted ha hI hh⟩
end alg1
section alg2
variable {a : U → V → ℝ}
lemma inv_lmx_step (ha : ∀ i j, 0 ≤ a i j) {s s' : AlgState U V} (hI : Inv .down a s)
    (h : LeximaxStep_v2 a s s') : Inv .down a s' := by
  cases h with
  | alg _ h => exact inv_step ha (some 0) (fun _ => ⟨0, rfl, le_rfl⟩) hI h
  | floor z _ hz => exact inv_freezeAtFloor ha hI hz
theorem inv_reach_down (ha : ∀ i j, 0 ≤ a i j) {s0 s : AlgState U V} (h0 : IsInitial .down a s0)
    (h : Relation.ReflTransGen (LeximaxStep_v2 a) s0 s) : Inv .down a s := by
  induction h with
  | refl => exact inv_initial ha h0
  | tail _ hst ih => exact inv_lmx_step ha ih hst
lemma halted_of_stuck_down (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V} (hI : Inv .down a s)
    (hs : ¬ ∃ s', LeximaxStep_v2 a s s') : Halted s := by
  intro hr
  by_cases hb : BinReady .down a s
  · obtain ⟨x, hx, hm⟩ := hb
    exact hs ⟨_, LeximaxStep_v2.alg _ _ (Step_v2.activate s x hx hm)⟩
  by_cases hf : SomeFullyRepaired .down a s
  · obtain ⟨x, hx, hfr⟩ := hf
    exact hs ⟨_, LeximaxStep_v2.alg _ _ (Step_v2.repaired s x hb hx hfr)⟩
  by_cases hl : ∃ e z z', IsLegitimate_v2 .down a s e z z'
  · obtain ⟨e, z, z', hl⟩ := hl
    exact hs ⟨_, LeximaxStep_v2.alg _ _ (Step_v2.legitimate s e z z' hb hl)⟩
  by_cases hz : ∃ z, ZeroFloor a s z
  · obtain ⟨z, hz⟩ := hz
    exact hs ⟨_, LeximaxStep_v2.floor s z hb hz⟩
  have hno : ¬ AnyEvent_v2 .down a s := by
    rintro (h | h | h)
    · exact hb h
    · exact hf h
    · exact hl h
  obtain ⟨δ, hδ, hmid, hend⟩ := progress ha (some 0) hI hr hno hz
  exact hs ⟨_, LeximaxStep_v2.alg _ _ (Step_v2.advance s δ hr hno hz hδ hmid hend)⟩
theorem thm10 : ∃ C : ℕ, ∀ (U V : Type) [Fintype U] [Fintype V] (a : U → V → ℝ),
    (∀ i j, 0 ≤ a i j) → ∀ s0 : AlgState U V, IsInitial .down a s0 →
    (¬ ∃ f : ℕ → AlgState U V, f 0 = s0 ∧ ∀ n, LeximaxStep_v2 a (f n) (f (n + 1))) ∧
    (∀ s, Relation.ReflTransGen (LeximaxStep_v2 a) s0 s → (¬ ∃ s', LeximaxStep_v2 a s s') →
      Halted s ∧ IsLeximaxCore a s.pay) ∧
    ∀ (f : ℕ → AlgState U V) (k : ℕ), f 0 = s0 →
      (∀ t < k, LeximaxStep_v2 a (f t) (f (t + 1))) →
      runCost a k ≤ C * numEdges a * numVertices U V ^ 3 ∧
      ∀ (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)), (∀ i j, a i j = (aq i j : ℝ)) →
        s0.pay = ((fun i => (p0.1 i : ℝ)), (fun j => (p0.2 j : ℝ))) →
        ∀ t ≤ k,
          (∀ x, ∃ q : ℚ, profit (f t).pay x = (q : ℝ) ∧
            bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C) ∧
          ∃ q : ℚ, (f t).clock = (q : ℝ) ∧ bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C := by
  obtain ⟨C, hC⟩ := leximax_complexity
  refine ⟨C, fun U V _ _ a ha s0 h0 => ⟨no_infinite_leximax ha h0, ?_, hC U V a ha s0 h0⟩⟩
  intro s hs hstuck
  have hI := inv_reach_down ha h0 hs
  have hh := halted_of_stuck_down ha hI hstuck
  exact ⟨hh, leximax_of_halted ha hI hh⟩
end alg2
end FCV2
end

section
open Finset AssignmentGame.CoreLP FairCoreImputations
namespace FCV2
variable {U V : Type*} [Fintype U] [Fintype V]
section exist
variable {a : U → V → ℝ}
lemma ms_core_closed (a : U → V → ℝ) : IsClosed (core a) := by
  have h : core a = {p : Payoff U V | ∑ i, p.1 i + ∑ j, p.2 j = worth a univ univ} ∩
      ⋂ A : Finset U, ⋂ B : Finset V,
        {p : Payoff U V | worth a A B ≤ ∑ i ∈ A, p.1 i + ∑ j ∈ B, p.2 j} := by
    ext p; simp [core]
  rw [h]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
  exact isClosed_iInter fun A => isClosed_iInter fun B =>
    isClosed_le continuous_const (by fun_prop)
lemma ms_core_bounded (a : U → V → ℝ) : Bornology.IsBounded (core a) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max (worth a univ univ) 0, fun p hp => ?_⟩
  have hnn := core_nonneg hp
  have hs := core_sum hp
  have h1 : ∀ i, p.1 i ≤ worth a univ univ := by
    intro i
    have := Finset.single_le_sum (f := p.1) (fun k _ => hnn (Sum.inl k)) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j, p.2 j := Finset.sum_nonneg fun k _ => hnn (Sum.inr k)
    linarith
  have h2 : ∀ j, p.2 j ≤ worth a univ univ := by
    intro j
    have := Finset.single_le_sum (f := p.2) (fun k _ => hnn (Sum.inr k)) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i, p.1 i := Finset.sum_nonneg fun k _ => hnn (Sum.inl k)
    linarith
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  refine max_le ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ p.1 i from hnn (Sum.inl i))]
    exact (h1 i).trans (le_max_left _ _)
  · refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ p.2 j from hnn (Sum.inr j))]
    exact (h2 j).trans (le_max_left _ _)
lemma ms_extreme_unique {d : Dir} {p : Payoff U V} {C : Set (U ⊕ V)} {m m' : ℝ}
    (h : IsExtremeValue d a p C m) (h' : IsExtremeValue d a p C m') : m = m' := by
  obtain ⟨⟨x, hx, hxe, rfl⟩, hall⟩ := h
  obtain ⟨⟨y, hy, hye, rfl⟩, hall'⟩ := h'
  have h1 := hall y hy hye
  have h2 := hall' x hx hxe
  cases d <;> simp only [Dir.sgn] at h1 h2 <;> linarith
lemma exists_maxmin (hne : (core a).Nonempty) (hess : ∃ x, IsEssential a x) :
    ∃ α, IsMaxMinProfit a α := by
  classical
  let E := Finset.univ.filter (fun x : U ⊕ V => IsEssential a x)
  have hE : E.Nonempty := by
    obtain ⟨x, hx⟩ := hess; exact ⟨x, by simp [E, hx]⟩
  let f : Payoff U V → ℝ := fun p => E.inf' hE (fun x => profit p x)
  have hf : Continuous f := by
    refine Continuous.finset_inf'_apply hE fun x _ => ?_
    rcases x with i | j
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  have hK : IsCompact (core a) :=
    Metric.isCompact_of_isClosed_isBounded (ms_core_closed a) (ms_core_bounded a)
  have hval : ∀ p : Payoff U V, IsExtremeValue .up a p Set.univ (f p) := by
    intro p
    obtain ⟨x, hxE, hx⟩ := Finset.exists_mem_eq_inf' hE (fun x => profit p x)
    refine ⟨⟨x, Set.mem_univ _, (Finset.mem_filter.1 hxE).2, hx.symm⟩, fun y _ hy => ?_⟩
    simp only [Dir.sgn, one_mul]
    exact Finset.inf'_le _ (by simp [E, hy])
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
  refine ⟨f p, ⟨p, hp, hval p⟩, ?_⟩
  rintro m ⟨q, hq, hm⟩
  rw [ms_extreme_unique hm (hval q)]
  exact hmax hq
lemma exists_initial_down {p : Payoff U V} (hp : p ∈ core a) (hess : ∃ x, IsEssential a x) :
    ∃ t : AlgState U V, IsInitial .down a t ∧ t.pay = p := by
  classical
  let E := Finset.univ.filter (fun x : U ⊕ V => IsEssential a x)
  have hE : E.Nonempty := by
    obtain ⟨x, hx⟩ := hess; exact ⟨x, by simp [E, hx]⟩
  obtain ⟨x, hxE, hx⟩ := Finset.exists_max_image E (fun x => profit p x) hE
  refine ⟨⟨p, profit p x, tightCore a,
    fun y => if IsFundamentalComponent a (h0Component a y) then .bin else .frozen, ∅⟩,
    ⟨hp, ⟨⟨x, Set.mem_univ _, (Finset.mem_filter.1 hxE).2, rfl⟩, fun y _ hy => ?_⟩,
      rfl, rfl, fun y => ⟨fun h => by simp [h], fun h => by simp [h]⟩⟩, rfl⟩
  simp only [Dir.sgn, neg_mul, one_mul, neg_le_neg_iff]
  exact hx y (by simp [E, hy])
end exist
section spread
variable {a : U → V → ℝ}
lemma maxmin_pos (ha : ∀ i j, 0 ≤ a i j) {α : ℝ} (h : IsMaxMinProfit a α) :
    (∃ q ∈ core a, ∀ x, IsEssential a x → α ≤ profit q x) ∧ 0 ≤ α := by
  obtain ⟨⟨q, hq, ⟨x, -, hxe, hx⟩, hall⟩, -⟩ := h
  refine ⟨⟨q, hq, fun y hy => ?_⟩, ?_⟩
  · have := hall y (Set.mem_univ _) hy; simpa [Dir.sgn] using this
  · rw [← hx]; exact core_nonneg hq x
lemma maxmin_le {α : ℝ} (h : IsMaxMinProfit a α) {q : Payoff U V} (hq : q ∈ core a)
    (hess : ∃ x, IsEssential a x) : ∃ x, IsEssential a x ∧ profit q x ≤ α := by
  classical
  let E := Finset.univ.filter (fun x : U ⊕ V => IsEssential a x)
  have hE : E.Nonempty := by
    obtain ⟨x, hx⟩ := hess; exact ⟨x, by simp [E, hx]⟩
  obtain ⟨x, hxE, hx⟩ := Finset.exists_min_image E (fun x => profit q x) hE
  have hxe : IsEssential a x := (Finset.mem_filter.1 hxE).2
  refine ⟨x, hxe, h.2 ⟨q, hq, ⟨x, Set.mem_univ _, hxe, rfl⟩, fun y _ hy => ?_⟩⟩
  simp only [Dir.sgn, one_mul]
  exact hx y (by simp [E, hy])
lemma ms_img_finite (p : Payoff U V) : (profit p '' {q | IsEssential a q}).Finite :=
  (Set.toFinite _).image _
lemma spread_le_of {p : Payoff U V} {lo hi : ℝ} (hne : ∃ x, IsEssential a x)
    (hlo : ∀ x, IsEssential a x → lo ≤ profit p x) (hhi : ∀ x, IsEssential a x → profit p x ≤ hi) :
    spread a p ≤ hi - lo := by
  obtain ⟨x, hx⟩ := hne
  have hn : (profit p '' {q | IsEssential a q}).Nonempty := ⟨_, x, hx, rfl⟩
  unfold spread
  have h1 : sSup (profit p '' {q | IsEssential a q}) ≤ hi :=
    csSup_le hn (by rintro _ ⟨y, hy, rfl⟩; exact hhi y hy)
  have h2 : lo ≤ sInf (profit p '' {q | IsEssential a q}) :=
    le_csInf hn (by rintro _ ⟨y, hy, rfl⟩; exact hlo y hy)
  linarith
lemma le_spread_of {q : Payoff U V} {x y : U ⊕ V} (hx : IsEssential a x) (hy : IsEssential a y) :
    profit q x - profit q y ≤ spread a q := by
  unfold spread
  have h1 : profit q x ≤ sSup (profit q '' {q | IsEssential a q}) :=
    le_csSup (ms_img_finite q).bddAbove ⟨x, hx, rfl⟩
  have h2 : sInf (profit q '' {q | IsEssential a q}) ≤ profit q y :=
    csInf_le (ms_img_finite q).bddBelow ⟨y, hy, rfl⟩
  linarith
end spread
section adv
variable {a : U → V → ℝ}
lemma ms_adv_profit (d : Dir) (s : AlgState U V) (δ : ℝ) (x : U ⊕ V) :
    profit (advanceBy d a s δ).pay x = profit s.pay x + rate d a s x * δ := by
  cases x <;> rfl
lemma ms_rate_neg_down {s : AlgState U V} {x : U ⊕ V} (h : rate .down a s x < 0) :
    s.status x = .active ∧ IsEssential a x ∧ ExtremeOnlyOn .down a s.pay (s.comp x) (sideOf x) := by
  unfold rate at h
  split_ifs at h with h1 h2 h3
  · exact ⟨h1.1, h1.2, h2⟩
  · norm_num [Dir.sgn] at h
  · simp at h
  · simp at h
lemma ms_rate_cases (d : Dir) (s : AlgState U V) (x : U ⊕ V) :
    rate d a s x = d.sgn ∨ rate d a s x = -d.sgn ∨ rate d a s x = 0 := by
  unfold rate; split_ifs <;> simp
lemma ms_rate_down_of_eoo {s : AlgState U V} {x : U ⊕ V} (hx : s.status x = .active)
    (he : IsEssential a x) (h : ExtremeOnlyOn .down a s.pay (s.comp x) (sideOf x)) :
    rate .down a s x = -1 := by
  unfold rate; rw [if_pos ⟨hx, he⟩, if_pos h]; rfl
lemma floor_advance (ha : ∀ i j, 0 ≤ a i j) {α : ℝ} (hα : 0 ≤ α) {s : AlgState U V}
    (hI : Inv .down a s) (hrun : Running s) (hno : ¬ AnyEvent_v2 .down a s)
    (hstop : ¬ FloorHit a α s) {δ : ℝ} (hδ : 0 < δ)
    (hmid : ∀ δ' ∈ Set.Ioo 0 δ, ¬ AnyEvent_v2 .down a (advanceBy .down a s δ') ∧
      ¬ FloorHit a α (advanceBy .down a s δ'))
    (hP : ∀ x, IsEssential a x → α ≤ profit s.pay x) :
    ∀ x, IsEssential a x → α ≤ profit (advanceBy .down a s δ).pay x := by
  intro x hx
  by_contra hlt
  push Not at hlt
  rw [ms_adv_profit] at hlt
  have hPx := hP x hx
  have hr : rate .down a s x < 0 := by
    by_contra hr; push Not at hr; nlinarith
  have hr1 : rate .down a s x = -1 := by
    have hs : Dir.down.sgn = (-1:ℝ) := rfl
    rcases ms_rate_cases .down s x with h | h | h
    · rw [h, hs]
    · rw [h, hs] at hr; norm_num at hr
    · rw [h] at hr; exact absurd hr (lt_irrefl 0)
  obtain ⟨hact, -, heoo⟩ := ms_rate_neg_down hr
  rw [hr1] at hlt
  rcases eq_or_lt_of_le (sub_nonneg.2 hPx) with h0 | hpos
  · exact hstop ⟨x, hact, hx, hr, by linarith⟩
  set δ1 := profit s.pay x - α with hδ1
  have hδ1lt : δ1 < δ := by linarith
  have hmid1 := hmid δ1 ⟨hpos, hδ1lt⟩
  have hI1 : Inv .down a (advanceBy .down a s δ1) :=
    inv_advance ha (some α) (fun _ => ⟨α, rfl, hα⟩) hI hrun hno hstop hpos
      (fun δ' hδ' => hmid δ' ⟨hδ'.1, hδ'.2.trans hδ1lt⟩)
  obtain ⟨σ, r, hA⟩ := hI.active x hact
  have hσ : sideOf x = σ := hI.orient ha hact hA heoo
  obtain ⟨hrc, -, ⟨y0, hy0, hy0s, hy0p⟩, -, -⟩ := hA
  have hy0c : y0 ∈ s.comp x := by
    have := h0_sub_comp hI.t0 r hy0
    rwa [show compOf s.T r = s.comp x from comp_eq_of_mem hrc] at this
  have hy0a : s.status y0 = .active := by rw [hI.status_comp hy0c, hact]
  have hy0e : IsEssential a y0 := essential_of_fund ha (hI.fund_of_ne (by rw [hy0a]; decide))
  have hcy : s.comp y0 = s.comp x := comp_eq_of_mem hy0c
  have heoo0 : ExtremeOnlyOn .down a s.pay (s.comp y0) (sideOf y0) := by
    rw [hcy, hy0s, ← hσ]; exact heoo
  have hy0r : rate .down a s y0 = -1 := ms_rate_down_of_eoo hy0a hy0e heoo0
  apply hmid1.2
  refine ⟨x, hact, hx, ?_, ?_⟩
  ·
    have hext : ExtremeOn .down a (advanceBy .down a s δ1).pay (s.comp x) σ := by
      refine ⟨(advanceBy .down a s δ1).clock, ⟨⟨y0, hy0c, hy0e, ?_⟩, fun w hw hwe => ?_⟩,
        y0, hy0c, hy0s, hy0e, ?_⟩
      · rw [ms_adv_profit, hy0r, hy0p]; simp [advanceBy, Dir.sgn]
      · exact hI1.level w (Or.inr (by rw [show (advanceBy .down a s δ1).status w = s.status w
          from rfl, hI.status_comp hw, hact]))
      · rw [ms_adv_profit, hy0r, hy0p]; simp [advanceBy, Dir.sgn]
    have hnot : ¬ ExtremeOn .down a (advanceBy .down a s δ1).pay (s.comp x) σ.opp := by
      intro hop
      apply hmid1.1
      refine Or.inr (Or.inl ⟨x, hact, ?_⟩)
      show IsFullyRepaired .down a (advanceBy .down a s δ1).pay (s.comp x)
      cases σ
      · exact ⟨hext, hop⟩
      · exact ⟨hop, hext⟩
    have h2 := ms_rate_down_of_eoo (s := advanceBy .down a s δ1) (x := x) hact hx
      (by show ExtremeOnlyOn .down a (advanceBy .down a s δ1).pay (s.comp x) (sideOf x)
          rw [hσ]; exact ⟨hext, hnot⟩)
    rw [h2]; norm_num
  · rw [ms_adv_profit, hr1]; linarith
end adv
section thm11
variable {a : U → V → ℝ}
lemma ms_status_cases (st : Status) :
    st = .bin ∨ st = .active ∨ st = .frozen ∨ st = .fullyRepaired := by
  cases st <;> simp
lemma ms_settled_of_not_ends {s s' : AlgState U V} (hne : ¬ EndsEpoch s s') {x : U ⊕ V}
    (hx : Settled s' x) : Settled s x := by
  by_contra h
  apply hne
  refine ⟨x, ?_, hx⟩
  rcases ms_status_cases (s.status x) with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd (Or.inl h1) h
  · exact absurd (Or.inr h1) h
lemma ms_bin_active_of_fund {s : AlgState U V} (hns : ∀ x, Settled s x → ¬ Fund a x)
    {x : U ⊕ V} (hx : Fund a x) : s.status x = .bin ∨ s.status x = .active := by
  rcases ms_status_cases (s.status x) with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd hx (hns x (Or.inl h1))
  · exact absurd hx (hns x (Or.inr h1))
lemma ms_witness (ha : ∀ i j, 0 ≤ a i j) {d : Dir} {s : AlgState U V} (hI : Inv d a s)
    {x : U ⊕ V} (hx : Settled s x) (hfx : Fund a x) {q : Payoff U V} (hq : q ∈ core a) :
    ∃ y, Fund a y ∧ d.sgn * profit q y ≤ d.sgn * s.clock := by
  by_cases hA : ∃ z, Settled s z ∧ profit q z ≠ profit s.pay z
  · obtain ⟨z, hz, hqz⟩ := hA
    obtain ⟨y, -, hlt, hle, -⟩ := cert_min ha hI hq hz hqz
    have hfy : Fund a y := by
      by_contra hnf
      have := const_of_not_fund hnf hI.core hq
      rw [this, sub_self, mul_zero] at hlt
      exact lt_irrefl _ hlt
    refine ⟨y, hfy, ?_⟩
    rw [mul_sub] at hlt
    linarith
  · push Not at hA
    obtain ⟨τ, ρ, hC, hJ⟩ := hI.cert
    obtain ⟨y, hys, hyf, hyτ⟩ := hJ x hx hfx
    refine ⟨y, hyf, ?_⟩
    rw [hA y hys, hyτ]
    exact (hC x hx).1
lemma ms_no_fund_of_halted {s : AlgState U V} (hns : ∀ x, Settled s x → ¬ Fund a x)
    (hh : Halted s) (x : U ⊕ V) : ¬ Fund a x := by
  intro hx
  rcases ms_bin_active_of_fund hns hx with h | h
  · exact hh ⟨x, Or.inl h⟩
  · exact hh ⟨x, Or.inr h⟩
lemma ms_spread_eq {p q : Payoff U V} (h : ∀ x, profit p x = profit q x) :
    spread a p = spread a q := by
  unfold spread
  have : profit p = profit q := funext h
  rw [this]
def PhInv (a : U → V → ℝ) : MSState U V → Prop
  | ⟨.one, s⟩ => Inv .up a s ∧ ∀ x, Settled s x → ¬ Fund a x
  | ⟨.two α, s⟩ => IsMaxMinProfit a α ∧ Inv .down a s ∧ (∀ x, Settled s x → ¬ Fund a x) ∧
      ∀ x, IsEssential a x → α ≤ profit s.pay x
  | ⟨.done, s⟩ => IsMinSpreadCore a s.pay
lemma ms_step_nochange {d : Dir} {stop : AlgState U V → Prop} {s s' : AlgState U V}
    (h : Step_v2 d a stop s s') (he : EndsEpoch s s') : s'.clock = s.clock ∧ s'.pay = s.pay := by
  obtain ⟨x0, hx0, hx0'⟩ := he
  rcases step_cases h with h1 | ⟨δ, rfl, -⟩
  · exact h1
  · exfalso
    have hst : (advanceBy d a s δ).status x0 = s.status x0 := rfl
    rw [hst] at hx0'
    rcases hx0 with h1 | h1 <;> rcases hx0' with h2 | h2 <;> rw [h1] at h2 <;> cases h2
lemma ph_end (ha : ∀ i j, 0 ≤ a i j) {s s' : AlgState U V} (hI : Inv .up a s)
    (hns : ∀ x, Settled s x → ¬ Fund a x) (h : LeximinStep_v2 a s s') (he : EndsEpoch s s')
    {α : ℝ} (hα : IsMaxMinProfit a α) : ∀ x, IsEssential a x → α ≤ profit s'.pay x := by
  have hI' : Inv .up a s' := inv_step ha none (fun h => absurd h not_up_eq_down) hI h
  have hcp := ms_step_nochange h he
  obtain ⟨x0, hx0, hx0'⟩ := he
  have hfx0 : Fund a x0 := hI.fund_of_ne (by rcases hx0 with h1 | h1 <;> rw [h1] <;> decide)
  obtain ⟨q, hq, hqα⟩ := (maxmin_pos ha hα).1
  obtain ⟨y, hyf, hy⟩ := ms_witness ha hI' hx0' hfx0 hq
  have hαΩ : α ≤ s.clock := by
    have := hqα y (essential_of_fund ha hyf)
    simp only [Dir.sgn, one_mul] at hy
    rw [hcp.1] at hy; linarith
  intro x hx
  rw [hcp.2]
  by_cases hfx : Fund a x
  · have := hI.level x (ms_bin_active_of_fund hns hfx)
    simp only [Dir.sgn, one_mul] at this
    linarith
  · rw [const_of_not_fund hfx hI.core hq]; exact hqα x hx
lemma ph_case2 (ha : ∀ i j, 0 ≤ a i j) (hess : ∃ x, IsEssential a x) {α : ℝ}
    (hα : IsMaxMinProfit a α) {s s' : AlgState U V} (hI : Inv .down a s)
    (hns : ∀ x, Settled s x → ¬ Fund a x) (hP : ∀ x, IsEssential a x → α ≤ profit s.pay x)
    (h : Step_v2 .down a (FloorHit a α) s s') (he : EndsEpoch s s') :
    IsMinSpreadCore a s'.pay := by
  have h0α := (maxmin_pos ha hα).2
  have h' : Step_v2 .down a (stopOf .down a (some α)) s s' := h
  have hI' := inv_step ha (some α) (fun _ => ⟨α, rfl, h0α⟩) hI h'
  have hcp := ms_step_nochange h he
  obtain ⟨x0, hx0, hx0'⟩ := he
  have hfx0 : Fund a x0 := hI.fund_of_ne (by rcases hx0 with h1 | h1 <;> rw [h1] <;> decide)
  refine ⟨hI'.core, fun q hq => ?_⟩
  obtain ⟨y1, hy1f, hy1⟩ := ms_witness ha hI' hx0' hfx0 hq
  obtain ⟨y2, hy2e, hy2⟩ := maxmin_le hα hq hess
  have hy1e := essential_of_fund ha hy1f
  simp only [Dir.sgn, neg_one_mul, neg_le_neg_iff] at hy1
  rw [hcp.1] at hy1
  rw [hcp.2]
  have key : ∀ z, IsEssential a z → profit s.pay z ≤ α + spread a q := by
    intro z hz
    by_cases hfz : Fund a z
    · have := hI.level z (ms_bin_active_of_fund hns hfz)
      simp only [Dir.sgn, neg_one_mul, neg_le_neg_iff] at this
      have := le_spread_of (q := q) hy1e hy2e
      linarith
    · rw [const_of_not_fund hfz hI.core hq]
      have := le_spread_of (q := q) hz hy2e
      linarith
  have := spread_le_of hess hP key
  linarith
lemma ph_case1 (ha : ∀ i j, 0 ≤ a i j) (hess : ∃ x, IsEssential a x) {α : ℝ}
    (hα : IsMaxMinProfit a α) {s : AlgState U V} (hI : Inv .down a s)
    (hns : ∀ x, Settled s x → ¬ Fund a x) (hP : ∀ x, IsEssential a x → α ≤ profit s.pay x)
    (hf : FloorHit a α s) : IsMinSpreadCore a s.pay := by
  obtain ⟨x, hact, hx, hr, hxα⟩ := hf
  have hxeq : profit s.pay x = α := le_antisymm hxα (hP x hx)
  obtain ⟨-, -, heoo⟩ := ms_rate_neg_down hr
  obtain ⟨σ, r, hA⟩ := hI.active x hact
  have hσ : sideOf x = σ := hI.orient ha hact hA heoo
  obtain ⟨hrc, -, ⟨y0, hy0, hy0s, hy0p⟩, -, hreach⟩ := hA
  have hy0f : Fund a y0 := by
    rw [fund_of_mem_h0 hy0]
    exact hI.fund_of_ne (by rw [hI.status_comp hrc, hact]; decide)
  have hy0e := essential_of_fund ha hy0f
  refine ⟨hI.core, fun q hq => ?_⟩
  have hm := gval_mono ha hI.tight hI.core hq (hreach x (mem_comp_self' _ _))
  have hh := gval_h0 (d := .down) (σ := σ) ha hI.core hq hy0
  rw [hh] at hm
  unfold gval at hm
  rw [if_pos hy0s, if_pos hσ] at hm
  simp only [Dir.sgn, one_mul, neg_one_mul] at hm
  obtain ⟨y2, hy2e, hy2⟩ := maxmin_le hα hq hess
  have hsp := le_spread_of (q := q) hy0e hx
  have key : ∀ z, IsEssential a z → profit s.pay z ≤ α + spread a q := by
    intro z hz
    by_cases hfz : Fund a z
    · have := hI.level z (ms_bin_active_of_fund hns hfz)
      simp only [Dir.sgn, neg_one_mul, neg_le_neg_iff] at this
      linarith
    · rw [const_of_not_fund hfz hI.core hq]
      have := le_spread_of (q := q) hz hy2e
      linarith
  have := spread_le_of hess hP key
  linarith
lemma ph_halt {s : AlgState U V} (hns : ∀ x, Settled s x → ¬ Fund a x) (hh : Halted s)
    (hc : s.pay ∈ core a) : IsMinSpreadCore a s.pay :=
  ⟨hc, fun q hq => le_of_eq (ms_spread_eq fun x =>
    const_of_not_fund (ms_no_fund_of_halted hns hh x) hc hq)⟩
lemma ms_initial_nofund {d : Dir} {t : AlgState U V} (ht : IsInitial d a t) :
    ∀ x, Settled t x → ¬ Fund a x := by
  intro x hx hfx
  have := (ht.2.2.2.2 x).1 hfx
  rcases hx with h1 | h1 <;> rw [this] at h1 <;> cases h1
lemma ph_step (ha : ∀ i j, 0 ≤ a i j) (hess : ∃ x, IsEssential a x) {σ σ' : MSState U V}
    (hP : PhInv a σ) (h : MinSpreadStep_v2 a σ σ') : PhInv a σ' := by
  cases h with
  | phase1 s s' h hne =>
    obtain ⟨hI, hns⟩ := hP
    exact ⟨inv_step ha none (fun h => absurd h not_up_eq_down) hI h,
      fun x hx => hns x (ms_settled_of_not_ends hne hx)⟩
  | phase1End s s' t α h he hα ht hp =>
    obtain ⟨hI, hns⟩ := hP
    refine ⟨hα, inv_initial ha ht, ms_initial_nofund ht, ?_⟩
    rw [hp]
    exact ph_end ha hI hns h he hα
  | phase1Halt s t α hs hα ht hp =>
    obtain ⟨hI, hns⟩ := hP
    refine ⟨hα, inv_initial ha ht, ms_initial_nofund ht, ?_⟩
    rw [hp]
    obtain ⟨q, hq, hqα⟩ := (maxmin_pos ha hα).1
    intro x hx
    rw [const_of_not_fund (ms_no_fund_of_halted hns hs x) hI.core hq]
    exact hqα x hx
  | phase2 α s s' h hne =>
    obtain ⟨hα, hI, hns, hP⟩ := hP
    have h0α := (maxmin_pos ha hα).2
    have h' : Step_v2 .down a (stopOf .down a (some α)) s s' := h
    refine ⟨hα, inv_step ha (some α) (fun _ => ⟨α, rfl, h0α⟩) hI h',
      fun x hx => hns x (ms_settled_of_not_ends hne hx), ?_⟩
    rcases step_cases h with ⟨-, hpay⟩ | ⟨δ, rfl, hrun, hno, hstop, hδ, hmid⟩
    · rw [hpay]; exact hP
    · exact floor_advance ha h0α hI hrun hno hstop hδ hmid hP
  | case2 α s s' h he =>
    obtain ⟨hα, hI, hns, hP⟩ := hP
    exact ph_case2 ha hess hα hI hns hP h he
  | case1 α s hno hf =>
    obtain ⟨hα, hI, hns, hP⟩ := hP
    exact ph_case1 ha hess hα hI hns hP hf
  | halt2 α s hs =>
    obtain ⟨hα, hI, hns, hP⟩ := hP
    exact ph_halt hns hs hI.core
lemma ph_init (ha : ∀ i j, 0 ≤ a i j) {σ0 : MSState U V} (h0 : IsMSInitial a σ0) :
    PhInv a σ0 := by
  cases σ0 with
  | mk ph s =>
    obtain ⟨hph, hin⟩ := h0
    change ph = MSPhase.one at hph
    subst hph
    change IsInitial .up a s at hin
    exact ⟨inv_initial ha hin, ms_initial_nofund hin⟩
lemma ph_reach (ha : ∀ i j, 0 ≤ a i j) (hess : ∃ x, IsEssential a x) {σ0 σ : MSState U V}
    (h0 : IsMSInitial a σ0) (h : Relation.ReflTransGen (MinSpreadStep_v2 a) σ0 σ) :
    PhInv a σ := by
  induction h with
  | refl => exact ph_init ha h0
  | tail _ hst ih => exact ph_step ha hess ih hst
lemma ms_exists_step_up (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V} (hI : Inv .up a s)
    (hr : Running s) : ∃ s', LeximinStep_v2 a s s' := by
  by_contra hs
  exact halted_of_stuck_up ha hI hs hr
lemma ms_exists_step_down (ha : ∀ i j, 0 ≤ a i j) {α : ℝ} {s : AlgState U V}
    (hI : Inv .down a s) (hr : Running s)
    (hnf : ¬ (¬ AnyEvent_v2 .down a s ∧ FloorHit a α s)) :
    ∃ s', Step_v2 .down a (FloorHit a α) s s' := by
  by_cases hb : BinReady .down a s
  · obtain ⟨x, hx, hm⟩ := hb
    exact ⟨_, Step_v2.activate s x hx hm⟩
  by_cases hf : SomeFullyRepaired .down a s
  · obtain ⟨x, hx, hfr⟩ := hf
    exact ⟨_, Step_v2.repaired s x hb hx hfr⟩
  by_cases hl : ∃ e z z', IsLegitimate_v2 .down a s e z z'
  · obtain ⟨e, z, z', hl⟩ := hl
    exact ⟨_, Step_v2.legitimate s e z z' hb hl⟩
  have hno : ¬ AnyEvent_v2 .down a s := by
    rintro (h | h | h)
    · exact hb h
    · exact hf h
    · exact hl h
  have hstop : ¬ FloorHit a α s := fun h => hnf ⟨hno, h⟩
  obtain ⟨δ, hδ, hmid, hend⟩ := progress ha (some α) hI hr hno hstop
  exact ⟨_, Step_v2.advance s δ hr hno hstop hδ hmid hend⟩
lemma ms_done_of_stuck (ha : ∀ i j, 0 ≤ a i j) (hess : ∃ x, IsEssential a x)
    {σ : MSState U V} (hP : PhInv a σ) (hs : ¬ ∃ σ', MinSpreadStep_v2 a σ σ') : σ.IsDone := by
  cases σ with
  | mk ph s =>
  cases ph with
  | one =>
    obtain ⟨hI, hns⟩ := hP
    obtain ⟨α, hα⟩ := exists_maxmin ⟨s.pay, hI.core⟩ hess
    by_cases hr : Running s
    · obtain ⟨s', h⟩ := ms_exists_step_up ha hI hr
      by_cases he : EndsEpoch s s'
      · have hI' := inv_step ha none (fun h => absurd h not_up_eq_down) hI h
        obtain ⟨t, ht, htp⟩ := exists_initial_down hI'.core hess
        exact (hs ⟨_, MinSpreadStep_v2.phase1End s s' t α h he hα ht htp⟩).elim
      · exact (hs ⟨_, MinSpreadStep_v2.phase1 s s' h he⟩).elim
    · obtain ⟨t, ht, htp⟩ := exists_initial_down hI.core hess
      exact (hs ⟨_, MinSpreadStep_v2.phase1Halt s t α hr hα ht htp⟩).elim
  | two α =>
    obtain ⟨hα, hI, hns, hP⟩ := hP
    by_cases hr : Running s
    · by_cases hc : ¬ AnyEvent_v2 .down a s ∧ FloorHit a α s
      · exact (hs ⟨_, MinSpreadStep_v2.case1 α s hc.1 hc.2⟩).elim
      · obtain ⟨s', h⟩ := ms_exists_step_down ha hI hr hc
        by_cases he : EndsEpoch s s'
        · exact (hs ⟨_, MinSpreadStep_v2.case2 α s s' h he⟩).elim
        · exact (hs ⟨_, MinSpreadStep_v2.phase2 α s s' h he⟩).elim
    · exact (hs ⟨_, MinSpreadStep_v2.halt2 α s hr⟩).elim
  | done => exact trivial
theorem thm11 (ha : ∀ i j, 0 ≤ a i j) (σ0 : MSState U V) (h0 : IsMSInitial a σ0) :
    (¬ ∃ f : ℕ → MSState U V, f 0 = σ0 ∧ ∀ n, MinSpreadStep_v2 a (f n) (f (n + 1))) ∧
    (∀ σ, Relation.ReflTransGen (MinSpreadStep_v2 a) σ0 σ →
      (¬ ∃ σ', MinSpreadStep_v2 a σ σ') → σ.IsDone) ∧
    (∀ σ, Relation.ReflTransGen (MinSpreadStep_v2 a) σ0 σ → σ.IsDone →
      IsMinSpreadCore a σ.state.pay) := by
  obtain ⟨x, -, hx, -⟩ := h0.2.2.1.1
  have hess : ∃ x, IsEssential a x := ⟨x, hx⟩
  refine ⟨no_infinite_minspread ha h0,
    fun σ h hs => ms_done_of_stuck ha hess (ph_reach ha hess h0 h) hs, fun σ h hd => ?_⟩
  have hP := ph_reach ha hess h0 h
  cases σ with
  | mk ph s =>
  cases ph with
  | done => exact hP
  | one => exact (hd : False).elim
  | two α => exact (hd : False).elim
end thm11
end FCV2
end

open FairCoreImputations AssignmentGame.CoreLP in
theorem solution {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (σ0 : MSState U V) (h0 : IsMSInitial a σ0) :
    (¬ ∃ f : ℕ → MSState U V, f 0 = σ0 ∧ ∀ n, MinSpreadStep_v2 a (f n) (f (n + 1))) ∧
    (∀ σ, Relation.ReflTransGen (MinSpreadStep_v2 a) σ0 σ →
      (¬ ∃ σ', MinSpreadStep_v2 a σ σ') → σ.IsDone) ∧
    (∀ σ, Relation.ReflTransGen (MinSpreadStep_v2 a) σ0 σ → σ.IsDone →
      IsMinSpreadCore a σ.state.pay) :=
  FCV2.thm11 ha σ0 h0
