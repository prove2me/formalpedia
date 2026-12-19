-- Prove2me | solution 1 for Gabric2026.lem_substitutions
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:37:16.471191+00:00
-- url     : https://prove2.me/submissions/b5966e31-f2f8-4fe3-9cd1-370a1ba7ee15

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

open Gabric2026

section
variable {α : Type*} [DecidableEq α] {u w : List α}

private theorem memPal : u ∈ palFactors w ↔ u <:+: w ∧ u ≠ [] ∧ u.reverse = u := by
  simp only [palFactors, factors, Finset.mem_filter, List.mem_toFinset, List.mem_flatMap,
    List.mem_inits, List.mem_tails, List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨⟨s, ha, hb⟩, h⟩; exact ⟨⟨s, hb, ha⟩, h⟩
  · rintro ⟨⟨s, ha, hb⟩, h⟩; exact ⟨⟨s, hb, ha⟩, h⟩

private theorem palMono (h : u <:+: w) : palFactors u ⊆ palFactors w := by
  intro v hv
  obtain ⟨h₁, h₂⟩ := memPal.mp hv
  exact memPal.mpr ⟨h₁.trans h, h₂⟩

private theorem newPrefix {a : α} (h : u ∈ palFactors (a :: w) \ palFactors w) :
    u <+: a :: w ∧ u ≠ [] ∧ u.reverse = u ∧ ¬ u <:+: w := by
  obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hf, he, hp⟩ := memPal.mp hu
  have hnot : ¬ u <:+: w := fun hw => hn (memPal.mpr ⟨hw, he, hp⟩)
  exact ⟨(List.infix_cons_iff.mp hf).resolve_right hnot, he, hp, hnot⟩

private theorem newBound (a : α) (w : List α) : (palFactors (a :: w) \ palFactors w).card ≤ 1 := by
  have unique : ∀ u ∈ palFactors (a :: w) \ palFactors w,
      ∀ v ∈ palFactors (a :: w) \ palFactors w, u <+: v → u = v := by
    intro u hu v hv huv
    obtain ⟨_, _, hp, hn⟩ := newPrefix hu
    obtain ⟨hv', _, hq, _⟩ := newPrefix hv
    have hs' : u <:+ v := by simpa only [hp, hq] using List.reverse_suffix.mpr huv
    obtain ⟨t, ht⟩ := hv'
    obtain ⟨s, hs⟩ := hs'
    cases s with
    | nil => exact hs
    | cons b s =>
      rw [← hs, List.cons_append, List.cons_append] at ht
      exact (hn ⟨s, t, (List.cons.inj ht).2⟩).elim
  apply Finset.card_le_one.mpr
  intro u hu v hv
  rcases List.prefix_or_prefix_of_prefix (newPrefix hu).1 (newPrefix hv).1 with h | h
  · exact unique u hu v hv h
  · exact (unique v hv u hu h).symm

private theorem palBound (w : List α) : (palFactors w).card ≤ w.length := by
  induction w with
  | nil => simp [palFactors, factors]
  | cons a w ih =>
    have sub := palMono (List.suffix_cons a w).isInfix
    have diff := newBound a w
    rw [List.length_cons, ← Finset.card_sdiff_add_card_eq_card sub]
    omega

end

private theorem richStep {α : Type*} [DecidableEq α] {a : α} {w : List α} (h : IsRich (a :: w)) :
    IsRich w ∧ ∃ p ∈ palFactors (a :: w) \ palFactors w, p.head? = some a := by
  have hb := palBound w
  have hs := palMono (List.suffix_cons a w).isInfix
  have hc := Finset.card_sdiff_add_card_eq_card hs
  unfold IsRich at *
  rw [List.length_cons] at h
  have hu := newBound a w
  refine ⟨by omega, ?_⟩
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (palFactors (a :: w) \ palFactors w).card by omega)
  obtain ⟨pref, hn, _⟩ := newPrefix hp
  obtain ⟨t,rfl,_⟩ := (List.prefix_cons_iff.mp pref).resolve_left hn
  exact ⟨_, hp, rfl⟩

private theorem revRich {α : Type*} [DecidableEq α] {w : List α} (h : IsRich w) : IsRich w.reverse := by
  have incl : palFactors w ⊆ palFactors w.reverse := by
    intro p hp
    obtain ⟨hi, hn, hr⟩ := memPal.mp hp
    exact memPal.mpr ⟨by simpa only [hr] using hi.reverse, hn, hr⟩
  apply le_antisymm (palBound _)
  rw [List.length_reverse, ← show (palFactors w).card = _ from h]
  exact Finset.card_le_card incl

private abbrev Word := List (Fin 2)
private def enc (a : Fin 2) (x : Word) := x.flatMap fun b => if b = a then [a] else [a,b]
private def mark (a : Fin 2) (x : Word) := enc a x ++ [a]

variable (a : Fin 2)

private theorem markCons (b : Fin 2) (x : Word) : mark a (b :: x) =
    if b = a then a :: mark a x else a :: b :: mark a x := by
  by_cases h : b = a <;> simp [mark, enc, h]

private theorem markHead (x : Word) : (mark a x).head? = some a := by
  cases x with
  | nil => rfl
  | cons b x => rw [markCons]; split <;> rfl

private theorem markInj : Function.Injective (mark a) := by
  intro x
  induction x with
  | nil =>
    rintro (_ | ⟨b, y⟩) h
    · rfl
    · rw [markCons] at h
      change [a] = _ at h
      split at h
      · have he := (List.cons.inj h).2
        have := markHead a y
        rw [← he] at this; contradiction
      · simp at h
  | cons b x ih =>
    rintro (_ | ⟨c, y⟩) h
    · rw [markCons] at h
      change _ = [a] at h
      split at h
      · have he := (List.cons.inj h).2
        have := markHead a x
        rw [he] at this; contradiction
      · simp at h
    rw [markCons, markCons] at h
    split at h <;> split at h
    · simp only [List.cons.injEq] at h
      congr 1 <;> first | assumption | exact ih h.2 | solve_by_elim | grind
    · have := congrArg List.head? (List.cons.inj h).2
      rw [markHead, List.head?_cons] at this; grind
    · have := congrArg List.head? (List.cons.inj h).2
      rw [markHead, List.head?_cons] at this; grind
    · simp only [List.cons.injEq] at h
      exact congr (congrArg List.cons h.2.1) (ih h.2.2)

private theorem markRev (x : Word) : (mark a x).reverse = mark a x.reverse := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [markCons, List.reverse_cons]
    split <;> rename_i h <;> simp only [List.reverse_cons, ih] <;>
      simp [mark, enc, h]

private theorem markFactor {p x : Word} (h : p <:+: x) : mark a p <:+: mark a x := by
  obtain ⟨s,t,rfl⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, mark a t = a :: v := by
    cases he : mark a t with
    | nil => have := markHead a t; rw [he] at this; contradiction
    | cons b v =>
      have := markHead a t; rw [he, List.head?_cons] at this
      exact ⟨v, by rw [Option.some.inj this]⟩
  refine ⟨enc a s, v, ?_⟩
  simp only [mark, enc, List.flatMap_append, List.append_assoc] at hv ⊢
  rw [hv]; rfl

private def extras (x : Word) := (palFactors x).filter fun p => p.head? ≠ some a

private theorem numExtras {x : Word} (hx : IsRich x) :
    (mark a x).length ≤ (palFactors x).card + 1 + (extras a x).card := by
  induction x with
  | nil => simp [mark, enc]; omega
  | cons b x ih =>
    obtain ⟨ht, p, hp, he⟩ := richStep hx
    have hs : extras a x ⊆ extras a (b :: x) := Finset.filter_subset_filter _
      (palMono (List.suffix_cons b x).isInfix)
    specialize ih ht
    unfold IsRich at ht hx
    rw [markCons, hx, List.length_cons]
    split
    · rw [List.length_cons]; have := Finset.card_le_card hs; omega
    · rename_i h
      have hs' : insert p (extras a x) ⊆ extras a (b :: x) := by
        apply Finset.insert_subset_iff.mpr
        exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, by simpa only [he, ne_eq,
          Option.some.injEq] using h⟩, hs⟩
      have hnot : p ∉ extras a x := fun hh => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mp hh).1
      have := Finset.card_le_card hs'
      rw [Finset.card_insert_of_notMem hnot] at this
      rw [List.length_cons, List.length_cons]; omega

private theorem encRich {x : Word} (hx : IsRich x) : IsRich (mark a x) := by
  let big := insert [] (palFactors x)
  let f := fun p : Word => (enc a p).tail
  have he : [] ∉ palFactors x := fun h => (memPal.mp h).2.1 rfl
  have bm : ∀ p ∈ big, mark a p ∈ palFactors (mark a x) := by
    intro p hp
    have h : p <:+: x ∧ p.reverse = p := by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨List.nil_infix, rfl⟩
      · exact ⟨(memPal.mp hp).1, (memPal.mp hp).2.2⟩
    exact memPal.mpr ⟨markFactor a h.1, by simp [mark], by rw [markRev, h.2]⟩
  have strip : ∀ p ∈ extras a x, mark a p = a :: (f p ++ [a]) ∧
      f p ≠ [] ∧ (f p).head? ≠ some a := by
    intro p hp
    obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hp
    cases p with
    | nil => exact ((memPal.mp hm).2.1 rfl).elim
    | cons b p =>
      have hb : b ≠ a := by simpa using hh
      simp [f, mark, enc, hb]
  have small : ∀ p ∈ extras a x, f p ∈ palFactors (mark a x) := by
    intro p hp
    obtain ⟨hf,hn,_⟩ := strip p hp
    obtain ⟨hi,_,hr⟩ := memPal.mp (bm p (Finset.mem_insert_of_mem (Finset.mem_filter.mp hp).1))
    rw [hf] at hi hr
    refine memPal.mpr ⟨(List.infix_cons List.infix_append_left).trans hi, hn, ?_⟩
    simpa using hr
  have dis : Disjoint (big.image (mark a)) ((extras a x).image f) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q,hq,hq'⟩ := Finset.mem_image.mp hv
    exact (strip q hq).2.2 (by rw [hq', markHead])
  have inj : Set.InjOn f (extras a x) := by
    intro p hp q hq eq
    apply markInj a
    rw [(strip p hp).1, (strip q hq).1, eq]
  have incl : big.image (mark a) ∪ (extras a x).image f ⊆ palFactors (mark a x) := by
    apply Finset.union_subset
    · exact Finset.image_subset_iff.mpr bm
    · exact Finset.image_subset_iff.mpr small
  apply le_antisymm (palBound _)
  refine le_trans ?_ (Finset.card_le_card incl)
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ (markInj a),
    Finset.card_image_of_injOn inj, Finset.card_insert_of_notMem he]
  exact numExtras a hx

private theorem rightForm (x : Word) : (mark 1 x.reverse).reverse = 1 :: subH x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons]
    have eq : (enc 1 x.reverse).reverse = subH x := by simpa [mark] using ih
    have app : enc 1 (x.reverse ++ [b]) = enc 1 x.reverse ++ enc 1 [b] := by simp [enc]
    rw [mark, app, List.reverse_append, List.reverse_append, eq]
    fin_cases b <;> simp [enc, subH]

theorem solution (x : List (Fin 2)) (hx : IsRich x) :
    IsRich (subL x ++ [0]) ∧ IsRich (1 :: subH x) := by
  constructor
  · have h : subL x = enc 0 x := by
      unfold subL enc
      congr 1
      funext b
      fin_cases b <;> rfl
    rw [h]
    exact encRich 0 hx
  · rw [← rightForm]
    exact revRich (encRich 1 (revRich hx))
