-- Prove2me | solution 1 for Prove2MeTournamentDominationConnectivity.incident_vertices_connected
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T21:22:08.293041+00:00
-- url     : https://prove2.me/submissions/e39036fc-48db-4d95-9c3d-659957758ca4

import Definitions.hex_28.hex_a6.Def_Prove2MeTournamentDominationConnectivity
import Mathlib

namespace TDCSol

open Prove2MeTournamentDominationConnectivity Finset

variable {n : ℕ} {A : Fin n → Fin n → Prop}

open Classical in
noncomputable def I (A : Fin n → Fin n → Prop) (v : Fin n) : Finset (Fin n) :=
  univ.filter (fun u => u = v ∨ A u v)

theorem mem_I {v u : Fin n} : u ∈ I A v ↔ u = v ∨ A u v := by
  classical
  simp [I]

theorem self_mem_I (v : Fin n) : v ∈ I A v := mem_I.2 (Or.inl rfl)

theorem dom_iff (S : Finset (Fin n)) : Dominating A S ↔ ∀ v, ∃ u ∈ S, u ∈ I A v := by
  constructor
  · intro h v
    by_cases hv : v ∈ S
    · exact ⟨v, hv, self_mem_I v⟩
    · obtain ⟨y, hy, hA⟩ := h v hv
      exact ⟨y, hy, mem_I.2 (Or.inr hA)⟩
  · intro h v hv
    obtain ⟨u, hu, hI⟩ := h v
    rcases mem_I.1 hI with rfl | hA
    · exact absurd hu hv
    · exact ⟨u, hu, hA⟩

theorem I_inter (h : Tournament A) (u v : Fin n) : ∃ w, w ∈ I A u ∧ w ∈ I A v := by
  by_cases huv : u = v
  · subst huv; exact ⟨u, self_mem_I u, self_mem_I u⟩
  · by_cases hA : A u v
    · exact ⟨u, self_mem_I u, mem_I.2 (Or.inr hA)⟩
    · have : A v u := by
        by_contra hvu
        exact hA ((h.2 u v huv).2 hvu)
      exact ⟨v, mem_I.2 (Or.inr this), self_mem_I v⟩

theorem exists_min_sub {α : Type*} [DecidableEq α] (P : Finset α → Prop) :
    ∀ Z : Finset α, P Z → ∃ Z' ⊆ Z, P Z' ∧ ∀ Z'' ⊆ Z', Z'' ≠ Z' → ¬ P Z'' := by
  intro Z
  induction Z using Finset.strongInduction with
  | H Z ih =>
    intro hZ
    by_cases hmin : ∀ Z'' ⊆ Z, Z'' ≠ Z → ¬ P Z''
    · exact ⟨Z, subset_rfl, hZ, hmin⟩
    · push Not at hmin
      obtain ⟨Z'', hsub, hne, hP⟩ := hmin
      obtain ⟨Z', h1, h2, h3⟩ := ih Z'' (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩) hP
      exact ⟨Z', h1.trans hsub, h2, h3⟩

theorem exists_minDom {S : Finset (Fin n)} (hS : Dominating A S) :
    ∃ S' ⊆ S, MinimalDominating A S' := by
  obtain ⟨S', h1, h2, h3⟩ := exists_min_sub (Dominating A) S hS
  exact ⟨S', h1, h2, h3⟩

theorem blocker {Z : Finset (Fin n)} (hZ : ∀ S, MinimalDominating A S → ∃ u ∈ S, u ∈ Z) :
    ∃ v, I A v ⊆ Z := by
  classical
  by_contra hno
  push Not at hno
  have hdom : Dominating A (univ \ Z) := by
    rw [dom_iff]
    intro v
    obtain ⟨u, hu, huZ⟩ := not_subset.1 (hno v)
    exact ⟨u, by simp [huZ], hu⟩
  obtain ⟨S', hS', hmin⟩ := exists_minDom hdom
  obtain ⟨u, hu, huZ⟩ := hZ S' hmin
  have := hS' hu
  simp only [mem_sdiff, mem_univ, true_and] at this
  exact this huZ

def Tr (A : Fin n → Fin n → Prop) (U Z : Finset (Fin n)) : Prop :=
  ∀ S, MinimalDominating A S → S ⊆ U → ∃ u ∈ S, u ∈ Z

def MinTr (A : Fin n → Fin n → Prop) (U Z : Finset (Fin n)) : Prop :=
  Z ⊆ U ∧ Tr A U Z ∧ ∀ Z' ⊆ Z, Z' ≠ Z → ¬ Tr A U Z'

theorem tr_I (U : Finset (Fin n)) (v : Fin n) : Tr A U (I A v ∩ U) := by
  intro S hS hSU
  obtain ⟨u, hu, hI⟩ := (dom_iff S).1 hS.1 v
  exact ⟨u, hu, mem_inter.2 ⟨hI, hSU hu⟩⟩

theorem exists_minTr_I (U : Finset (Fin n)) (v : Fin n) : ∃ a ⊆ I A v ∩ U, MinTr A U a := by
  classical
  obtain ⟨a, h1, h2, h3⟩ := exists_min_sub (Tr A U) _ (tr_I U v)
  exact ⟨a, h1, h1.trans inter_subset_right, h2, h3⟩

theorem no_common (h : Tournament A) (U : Finset (Fin n)) {T : Finset (Fin n)}
    (hT : MinimalDominating A T) (hTU : Disjoint T U) {z : Fin n}
    (hz : ∀ a, MinTr A U a → z ∈ a) (hzU : z ∈ U) : False := by
  have hzI : ∀ v, z ∈ I A v := by
    intro v
    obtain ⟨a, ha, hmin⟩ := exists_minTr_I (A := A) U v
    exact (mem_inter.1 (ha (hz a hmin))).1
  have hzT : z ∈ T := by
    by_contra hzT
    obtain ⟨y, hy, hA⟩ := hT.1 z hzT
    have hyz : y ≠ z := fun e => hzT (e ▸ hy)
    rcases mem_I.1 (hzI y) with e | hzy
    · exact hyz e.symm
    · exact (h.2 z y (Ne.symm hyz)).1 hzy hA
  exact disjoint_left.1 hTU hzT hzU

theorem split_parts {X a b : Finset (Fin n)} (ha : a ⊆ X) (hb : b ⊆ univ \ X) :
    (a ∪ b) ∩ X = a ∧ (a ∪ b) ∩ (univ \ X) = b := by
  constructor
  · ext u
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · have := hb h1; simp at this; exact absurd h2 this
    · intro hu; exact ⟨Or.inl hu, ha hu⟩
  · ext u
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · have := ha h1; simp at h2; exact absurd this h2
      · exact h1
    · intro hu; exact ⟨Or.inr hu, hb hu⟩

theorem exists_w (X : Finset (Fin n))
    (hside : ∀ S, MinimalDominating A S → S ⊆ X ∨ S ⊆ univ \ X)
    {a b : Finset (Fin n)} (ha : MinTr A X a) (hb : MinTr A (univ \ X) b) :
    ∃ w, I A w = a ∪ b := by
  classical
  obtain ⟨w, hw⟩ := blocker (A := A) (Z := a ∪ b) (by
    intro S hS
    rcases hside S hS with hSX | hSY
    · obtain ⟨u, hu, hua⟩ := ha.2.1 S hS hSX; exact ⟨u, hu, mem_union_left _ hua⟩
    · obtain ⟨u, hu, hub⟩ := hb.2.1 S hS hSY; exact ⟨u, hu, mem_union_right _ hub⟩)
  refine ⟨w, ?_⟩
  have hXa : I A w ∩ X = a := by
    by_contra hne
    apply ha.2.2 (I A w ∩ X) ?_ hne (tr_I X w)
    intro u hu
    rw [mem_inter] at hu
    rcases mem_union.1 (hw hu.1) with h1 | h1
    · exact h1
    · have := hb.1 h1; simp only [mem_sdiff, mem_univ, true_and] at this; exact absurd hu.2 this
  have hYb : I A w ∩ (univ \ X) = b := by
    by_contra hne
    apply hb.2.2 (I A w ∩ (univ \ X)) ?_ hne (tr_I _ w)
    intro u hu
    rw [mem_inter] at hu
    rcases mem_union.1 (hw hu.1) with h1 | h1
    · have := ha.1 h1; simp only [mem_sdiff, mem_univ, true_and] at hu; exact absurd this hu.2
    · exact h1
  rw [← hXa, ← hYb, ← inter_union_distrib_left, union_sdiff_of_subset (subset_univ X), inter_univ]

theorem antisymm_I (h : Tournament A) {u v : Fin n} (huv : u ≠ v) (h1 : u ∈ I A v)
    (h2 : v ∈ I A u) : False := by
  rcases mem_I.1 h1 with e | h1
  · exact huv e
  rcases mem_I.1 h2 with e | h2
  · exact huv e.symm
  exact (h.2 u v huv).1 h1 h2

theorem main (h : Tournament A) (x y : Fin n) (hx : ∃ S, MinimalDominating A S ∧ x ∈ S)
    (hy : ∃ T, MinimalDominating A T ∧ y ∈ T) : Relation.ReflTransGen (CoOccur A) x y := by
  classical
  by_contra hxy
  set X := univ.filter (fun z => Relation.ReflTransGen (CoOccur A) x z) with hX
  have memX : ∀ z, z ∈ X ↔ Relation.ReflTransGen (CoOccur A) x z := by intro z; simp [hX]
  set Y := univ \ X with hY
  have hside : ∀ S, MinimalDominating A S → S ⊆ X ∨ S ⊆ Y := by
    intro S hS
    by_cases hm : ∃ z ∈ S, z ∈ X
    · obtain ⟨z, hz, hzX⟩ := hm
      left; intro u hu
      rw [memX] at hzX ⊢
      exact hzX.tail ⟨S, hS, hz, hu⟩
    · push Not at hm
      right; intro u hu; simp [hY, hm u hu]
  obtain ⟨S0, hS0, hxS0⟩ := hx
  obtain ⟨T0, hT0, hyT0⟩ := hy
  have hS0X : S0 ⊆ X := by
    rcases hside S0 hS0 with h1 | h1
    · exact h1
    · have := h1 hxS0
      simp only [hY, mem_sdiff, mem_univ, true_and, memX] at this
      exact absurd Relation.ReflTransGen.refl this
  have hT0Y : T0 ⊆ Y := by
    rcases hside T0 hT0 with h1 | h1
    · exact absurd ((memX y).1 (h1 hyT0)) hxy
    · exact h1
  have hYX : Y = univ \ X := rfl
  have hdisjT : Disjoint T0 X := by
    rw [disjoint_left]; intro u hu huX
    have := hT0Y hu; simp only [hY, mem_sdiff, mem_univ, true_and] at this; exact this huX
  have hdisjS : Disjoint S0 Y := by
    rw [disjoint_left]; intro u hu huY
    have := hS0X hu; simp only [hY, mem_sdiff, mem_univ, true_and] at huY; exact huY this
  set PX := X.powerset.filter (MinTr A X) with hPX
  set PY := Y.powerset.filter (MinTr A Y) with hPY
  have memPX : ∀ a, a ∈ PX ↔ MinTr A X a := fun a => by
    simp only [hPX, mem_filter, mem_powerset]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have memPY : ∀ b, b ∈ PY ↔ MinTr A Y b := fun b => by
    simp only [hPY, mem_filter, mem_powerset]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  -- at least two minimal transversals on each side
  have twoX : 2 ≤ PX.card := by
    by_contra hlt
    push Not at hlt
    obtain ⟨a, -, ha⟩ := exists_minTr_I (A := A) X x
    obtain ⟨z, hzS, hza⟩ := ha.2.1 S0 hS0 hS0X
    apply no_common h X hT0 hdisjT (z := z) _ (ha.1 hza)
    intro a' ha'
    have : a' = a := card_le_one.1 (by omega) a' ((memPX a').2 ha') a ((memPX a).2 ha)
    rw [this]; exact hza
  have twoY : 2 ≤ PY.card := by
    by_contra hlt
    push Not at hlt
    obtain ⟨b, -, hb⟩ := exists_minTr_I (A := A) Y y
    obtain ⟨z, hzT, hzb⟩ := hb.2.1 T0 hT0 hT0Y
    apply no_common h Y hS0 hdisjS (z := z) _ (hb.1 hzb)
    intro b' hb'
    have : b' = b := card_le_one.1 (by omega) b' ((memPY b').2 hb') b ((memPY b).2 hb)
    rw [this]; exact hzb
  -- the representatives
  have hW : ∀ ab ∈ PX ×ˢ PY, ∃ w, I A w = ab.1 ∪ ab.2 := by
    intro ab hab
    rw [mem_product] at hab
    exact exists_w X hside ((memPX _).1 hab.1) ((memPY _).1 hab.2)
  have : Nonempty (Fin n) := ⟨x⟩
  choose! W hW using hW
  have hWinj : ∀ ab ∈ PX ×ˢ PY, ∀ ab' ∈ PX ×ˢ PY, W ab = W ab' → ab = ab' := by
    intro ab hab ab' hab' he
    have e := hW ab hab
    rw [he, hW ab' hab'] at e
    rw [mem_product] at hab hab'
    have s1 := split_parts ((memPX _).1 hab.1).1 ((memPY _).1 hab.2).1
    have s2 := split_parts ((memPX _).1 hab'.1).1 ((memPY _).1 hab'.2).1
    refine Prod.ext ?_ ?_
    · rw [← s1.1, ← s2.1, e]
    · rw [← s1.2, ← s2.2, e]
  have hWmem : ∀ ab ∈ PX ×ˢ PY, W ab ∈ ab.1 ∪ ab.2 := fun ab hab => by
    rw [← hW ab hab]; exact self_mem_I _
  -- counting
  set F := (PX ×ˢ PY).filter (fun ab => W ab ∈ ab.1) with hF
  set G := (PX ×ˢ PY).filter (fun ab => W ab ∉ ab.1) with hG
  have hFG : F.card + G.card = PX.card * PY.card := by
    rw [hF, hG, card_filter_add_card_filter_not, card_product]
  have hFc : F.card ≤ PX.card := by
    refine card_le_card_of_injOn Prod.fst (fun ab hab => (mem_product.1 (mem_filter.1 hab).1).1) ?_
    intro ab hab ab' hab' he
    rw [coe_filter, Set.mem_setOf_eq] at hab hab'
    by_contra hne
    have hWne : W ab ≠ W ab' := fun e => hne (hWinj ab hab.1 ab' hab'.1 e)
    apply antisymm_I h hWne
    · rw [hW ab' hab'.1]; exact mem_union_left _ (by rw [← he]; exact hab.2)
    · rw [hW ab hab.1]; exact mem_union_left _ (by rw [he]; exact hab'.2)
  have hGc : G.card ≤ PY.card := by
    refine card_le_card_of_injOn Prod.snd (fun ab hab => (mem_product.1 (mem_filter.1 hab).1).2) ?_
    intro ab hab ab' hab' he
    rw [coe_filter, Set.mem_setOf_eq] at hab hab'
    have h1 : W ab ∈ ab.2 := by
      rcases mem_union.1 (hWmem ab hab.1) with h' | h'
      · exact absurd h' hab.2
      · exact h'
    have h2 : W ab' ∈ ab'.2 := by
      rcases mem_union.1 (hWmem ab' hab'.1) with h' | h'
      · exact absurd h' hab'.2
      · exact h'
    by_contra hne
    have hWne : W ab ≠ W ab' := fun e => hne (hWinj ab hab.1 ab' hab'.1 e)
    apply antisymm_I h hWne
    · rw [hW ab' hab'.1]; exact mem_union_right _ (by rw [← he]; exact h1)
    · rw [hW ab hab.1]; exact mem_union_right _ (by rw [he]; exact h2)
  have hp : PX.card = 2 := by nlinarith
  have hq : PY.card = 2 := by nlinarith
  obtain ⟨a1, a2, ha12, hPXe⟩ := card_eq_two.1 hp
  obtain ⟨b1, b2, hb12, hPYe⟩ := card_eq_two.1 hq
  have ha1 : a1 ∈ PX := by rw [hPXe]; simp
  have ha2 : a2 ∈ PX := by rw [hPXe]; simp
  have hb1 : b1 ∈ PY := by rw [hPYe]; simp
  have hb2 : b2 ∈ PY := by rw [hPYe]; simp
  have hdA : ∀ z, z ∈ a1 → z ∈ a2 → False := by
    intro z hz1 hz2
    apply no_common h X hT0 hdisjT (z := z) _ (((memPX a1).1 ha1).1 hz1)
    intro a ha
    have : a ∈ PX := (memPX a).2 ha
    rw [hPXe] at this
    rcases mem_insert.1 this with rfl | this
    · exact hz1
    · rw [mem_singleton.1 this]; exact hz2
  have hdB : ∀ z, z ∈ b1 → z ∈ b2 → False := by
    intro z hz1 hz2
    apply no_common h Y hS0 hdisjS (z := z) _ (((memPY b1).1 hb1).1 hz1)
    intro b hb
    have : b ∈ PY := (memPY b).2 hb
    rw [hPYe] at this
    rcases mem_insert.1 this with rfl | this
    · exact hz1
    · rw [mem_singleton.1 this]; exact hz2
  have m11 : (a1, b1) ∈ PX ×ˢ PY := mem_product.2 ⟨ha1, hb1⟩
  have m22 : (a2, b2) ∈ PX ×ˢ PY := mem_product.2 ⟨ha2, hb2⟩
  obtain ⟨u, hu1, hu2⟩ := I_inter h (W (a1, b1)) (W (a2, b2))
  rw [hW _ m11] at hu1
  rw [hW _ m22] at hu2
  have sXa1 := ((memPX a1).1 ha1).1
  have sXa2 := ((memPX a2).1 ha2).1
  have sYb1 := ((memPY b1).1 hb1).1
  have sYb2 := ((memPY b2).1 hb2).1
  rcases mem_union.1 hu1 with h1 | h1 <;> rcases mem_union.1 hu2 with h2 | h2
  · exact hdA u h1 h2
  · have := sYb2 h2; simp only [hY, mem_sdiff, mem_univ, true_and] at this; exact this (sXa1 h1)
  · have := sYb1 h1; simp only [hY, mem_sdiff, mem_univ, true_and] at this; exact this (sXa2 h2)
  · exact hdB u h1 h2

end TDCSol

theorem solution (n : ℕ) (A : Fin n → Fin n → Prop)
    (h : Prove2MeTournamentDominationConnectivity.Tournament A) :
    ∀ x y : Fin n,
      (∃ S : Finset (Fin n), Prove2MeTournamentDominationConnectivity.MinimalDominating A S ∧ x ∈ S) →
      (∃ T : Finset (Fin n), Prove2MeTournamentDominationConnectivity.MinimalDominating A T ∧ y ∈ T) →
      Relation.ReflTransGen (Prove2MeTournamentDominationConnectivity.CoOccur A) x y :=
  fun x y hx hy => TDCSol.main h x y hx hy
