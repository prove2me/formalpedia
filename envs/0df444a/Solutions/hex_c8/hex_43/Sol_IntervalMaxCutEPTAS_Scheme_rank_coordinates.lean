-- Prove2me | solution 1 for IntervalMaxCutEPTAS.Scheme.rank_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:52:14.84945+00:00
-- url     : https://prove2.me/submissions/1f023428-b5d3-403a-8029-8593a4957d43

import Mathlib
import Definitions.hex_ac.hex_ec.Def_IntervalMaxCutEPTAS_Scheme_Rank

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.MA

open IntervalMaxCutEPTAS.Scheme

variable {n : ℕ}

def etag : Fin n ⊕ Fin n → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

def eidx : Fin n ⊕ Fin n → ℕ := Sum.elim (fun v => v.val) (fun v => v.val)

def ekey {R : Type} [LinearOrder R] (I : Rep R n) (a : Fin n ⊕ Fin n) : R ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (I.ends a, toLex (etag a, eidx a))

theorem ekey_inj {R : Type} [LinearOrder R] (I : Rep R n) : Function.Injective (ekey I) := by
  intro a b h
  simp only [ekey, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨_, h2, h3⟩ := h
  rcases a with a | a <;> rcases b with b | b <;> simp_all [etag, eidx, Fin.ext_iff]

theorem ekey_lt {R : Type} [LinearOrder R] (I : Rep R n) (a b : Fin n ⊕ Fin n) :
    ekey I a < ekey I b ↔ I.ends a < I.ends b ∨ (I.ends a = I.ends b ∧
      (etag a < etag b ∨ (etag a = etag b ∧ eidx a < eidx b))) := by
  simp only [ekey, Prod.Lex.toLex_lt_toLex]

noncomputable def epos {R : Type} [LinearOrder R] (I : Rep R n) (a : Fin n ⊕ Fin n) : ℕ :=
  1 + (Finset.univ.filter (fun b => ekey I b < ekey I a)).card

theorem epos_strict {R : Type} [LinearOrder R] (I : Rep R n) (a b : Fin n ⊕ Fin n)
    (h : ekey I a < ekey I b) : epos I a < epos I b := by
  unfold epos
  have : (Finset.univ.filter (fun c => ekey I c < ekey I a)) ⊂
      (Finset.univ.filter (fun c => ekey I c < ekey I b)) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [h], by simp⟩
    · intro c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro hc; exact hc.trans h
  have := Finset.card_lt_card this
  omega

theorem epos_inj {R : Type} [LinearOrder R] (I : Rep R n) : Function.Injective (epos I) := by
  intro a b h
  by_contra hne
  rcases lt_trichotomy (ekey I a) (ekey I b) with h1 | h1 | h1
  · exact absurd h (epos_strict I a b h1).ne
  · exact hne (ekey_inj I h1)
  · exact absurd h (epos_strict I b a h1).ne'

theorem epos_range {R : Type} [LinearOrder R] (I : Rep R n) (a : Fin n ⊕ Fin n) :
    1 ≤ epos I a ∧ epos I a ≤ 2 * n := by
  unfold epos
  refine ⟨by omega, ?_⟩
  have : (Finset.univ.filter (fun b => ekey I b < ekey I a)) ⊆ Finset.univ.erase a := by
    intro c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    intro hc; exact ⟨fun h => by subst h; exact lt_irrefl _ hc, trivial⟩
  have h2 := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin] at h2
  have : 0 < 2 * n := by
    rcases a with v | v <;> exact by have := v.pos; omega
  omega

theorem epos_admissible {R : Type} [LinearOrder R] (I : Rep R n) : AdmissibleOrder I (epos I) := by
  refine ⟨epos_range I, epos_inj I, ?_, ?_⟩
  · intro a b h; exact epos_strict I a b ((ekey_lt I a b).2 (Or.inl h))
  · intro u v h
    refine epos_strict I _ _ ((ekey_lt I _ _).2 (Or.inr ⟨h, Or.inl ?_⟩))
    simp [etag]

theorem admissible_transfer {R R' : Type} [LinearOrder R] [LinearOrder R'] (I : Rep R n)
    (J : Rep R' n) (h : ∀ a b, I.ends a ≤ I.ends b ↔ J.ends a ≤ J.ends b)
    (pos : Fin n ⊕ Fin n → ℕ) (hJ : AdmissibleOrder J pos) : AdmissibleOrder I pos := by
  obtain ⟨h1, h2, h3, h4⟩ := hJ
  refine ⟨h1, h2, ?_, ?_⟩
  · intro a b hab
    apply h3
    have := (not_congr (h b a)).1 (not_le.2 hab)
    exact not_le.1 this
  · intro u v huv
    apply h4
    have e1 := (h (Sum.inl u) (Sum.inr v)).1 (le_of_eq (by simpa [Rep.ends] using huv))
    have e2 := (h (Sum.inr v) (Sum.inl u)).1 (le_of_eq (by simpa [Rep.ends] using huv.symm))
    exact le_antisymm (by simpa [Rep.ends] using e1) (by simpa [Rep.ends] using e2)

theorem admissible_lr {R : Type} [LinearOrder R] (I : Rep R n) (pos : Fin n ⊕ Fin n → ℕ)
    (h : AdmissibleOrder I pos) (u v : Fin n) :
    I.l u ≤ I.r v ↔ pos (Sum.inl u) ≤ pos (Sum.inr v) := by
  obtain ⟨_, _, h3, h4⟩ := h
  constructor
  · intro huv
    rcases lt_or_eq_of_le huv with h' | h'
    · exact (h3 (Sum.inl u) (Sum.inr v) (by simpa [Rep.ends] using h')).le
    · exact (h4 u v h').le
  · intro hp
    by_contra hc
    have := h3 (Sum.inr v) (Sum.inl u) (by simpa [Rep.ends] using not_le.1 hc)
    omega

def rankOf {R : Type} [LinearOrder R] (I : Rep R n) (pos : Fin n ⊕ Fin n → ℕ)
    (h : AdmissibleOrder I pos) : RankRep n where
  l := fun v => pos (Sum.inl v)
  r := fun v => pos (Sum.inr v)
  inj := by
    have : endsOf (fun v => pos (Sum.inl v)) (fun v => pos (Sum.inr v)) = pos := by
      funext a; rcases a with a | a <;> rfl
    rw [this]; exact h.2.1
  range := by
    have : endsOf (fun v => pos (Sum.inl v)) (fun v => pos (Sum.inr v)) = pos := by
      funext a; rcases a with a | a <;> rfl
    rw [this]; exact h.1
  lt := by
    intro v
    have h1 := (admissible_lr I pos h v v).1 (I.le v)
    have h2 : pos (Sum.inl v) ≠ pos (Sum.inr v) := fun e => by
      have := h.2.1 e; simp at this
    omega

theorem rankOf_ends {R : Type} [LinearOrder R] (I : Rep R n) (pos : Fin n ⊕ Fin n → ℕ)
    (h : AdmissibleOrder I pos) : (rankOf I pos h).ends = pos := by
  funext a; rcases a with a | a <;> rfl

theorem rankOf_graph {R : Type} [LinearOrder R] (I : Rep R n) (pos : Fin n ⊕ Fin n → ℕ)
    (h : AdmissibleOrder I pos) : (rankOf I pos h).graph = I.graph := by
  ext u v
  simp only [RankRep.graph, RankRep.toRep, Rep.graph, max_le_iff, le_min_iff]
  have a1 := admissible_lr I pos h u u
  have a2 := admissible_lr I pos h u v
  have a3 := admissible_lr I pos h v u
  have a4 := admissible_lr I pos h v v
  simp only [rankOf]
  constructor
  · rintro ⟨hne, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨hne, ⟨a1.2 h1, a3.2 h2⟩, a2.2 h3, a4.2 h4⟩
  · rintro ⟨hne, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨hne, ⟨a1.1 h1, a3.1 h2⟩, a2.1 h3, a4.1 h4⟩

theorem rank_coordinates_core {R : Type} [LinearOrder R] (I : Rep R n) :
    (∃ pos, AdmissibleOrder I pos) ∧
    ∀ pos, AdmissibleOrder I pos →
      (∀ u v, I.l u ≤ I.r v ↔ pos (Sum.inl u) ≤ pos (Sum.inr v)) ∧
      ∃ ρ : RankRep n, ρ.ends = pos ∧ ρ.graph = I.graph :=
  ⟨⟨epos I, epos_admissible I⟩, fun pos h =>
    ⟨admissible_lr I pos h, rankOf I pos h, rankOf_ends I pos h, rankOf_graph I pos h⟩⟩

end IntervalMaxCutEPTAS.MA

open IntervalMaxCutEPTAS.Scheme

theorem solution {R : Type} [LinearOrder R] {n : ℕ} (I : Rep R n) :
    (∃ pos, AdmissibleOrder I pos) ∧
    ∀ pos, AdmissibleOrder I pos →
      (∀ u v, I.l u ≤ I.r v ↔ pos (Sum.inl u) ≤ pos (Sum.inr v)) ∧
      ∃ ρ : RankRep n, ρ.ends = pos ∧ ρ.graph = I.graph :=
  IntervalMaxCutEPTAS.MA.rank_coordinates_core I
