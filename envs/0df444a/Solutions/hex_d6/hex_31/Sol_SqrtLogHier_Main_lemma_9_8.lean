-- Prove2me | solution 1 for SqrtLogHier.Main.lemma_9_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:24:12.247466+00:00
-- url     : https://prove2.me/submissions/2626fcdd-14c5-45b2-b440-b06a25ab3aef

import Mathlib
import Definitions.hex_c2.hex_d0.Def_SqrtLogHier_Main_StringArrays

set_option autoImplicit false

namespace SLH98
open SqrtLogHier.Main

variable {β : Type}

lemma substrs_finite (T : List β) : (substrs T).Finite := by
  classical
  apply (T.sublists.toFinset.finite_toSet).subset
  intro U hU
  simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_sublists]
  exact hU.2.sublist

/-- Substrings without the separator lie in `A` or in `B`. -/
lemma infix_split {A B U : List β} {x : β} (hxU : x ∉ U)
    (h : U <:+: A ++ x :: B) : U <:+: A ∨ U <:+: B := by
  obtain ⟨pre, suf, h⟩ := h
  rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · left; exact ⟨pre, a', h1.symm⟩
  · rcases c' with _ | ⟨y, c''⟩
    · left; exact ⟨pre, [], by simpa using h1⟩
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, hB⟩ := h2
      rcases List.append_eq_append_iff.1 h1 with ⟨a'', h3, h4⟩ | ⟨c3, h3, h4⟩
      · exact absurd (h4 ▸ List.mem_append_right _ List.mem_cons_self) hxU
      · rcases c3 with _ | ⟨z, c4⟩
        · simp at h4; exact absurd (h4 ▸ List.mem_cons_self) hxU
        · simp only [List.cons_append, List.cons.injEq] at h4
          obtain ⟨rfl, h5⟩ := h4
          right
          exact ⟨c4, suf, by rw [hB, h5, List.append_assoc]⟩

lemma not_mem_of_substr {T U : List β} {x : β} (hT : x ∉ T) (hU : U ∈ substrs T) : x ∉ U :=
  fun h => hT (hU.2.subset h)

def Sh (A B : List β) (x : β) : Set (List β) :=
  {U | ∃ s t, s <:+ A ∧ t <+: B ∧ U = s ++ x :: t}

lemma substrs_eq {A B : List β} {x : β} (hA : x ∉ A) (hB : x ∉ B) :
    substrs (A ++ x :: B) = (substrs A ∪ substrs B) ∪ Sh A B x := by
  ext U
  constructor
  · rintro ⟨hne, hinf⟩
    by_cases hxU : x ∈ U
    · right
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hxU
      obtain ⟨pre, suf, h⟩ := hinf
      have : (pre ++ s) ++ x :: (t ++ suf) = A ++ x :: B := by simpa using h
      obtain ⟨h1, -, h2⟩ := (List.append_cons_inj_of_notMem hA hB).1 this.symm
      exact ⟨s, t, ⟨pre, h1.symm⟩, ⟨suf, h2.symm⟩, rfl⟩
    · left
      rcases infix_split hxU hinf with h | h
      · exact Or.inl ⟨hne, h⟩
      · exact Or.inr ⟨hne, h⟩
  · rintro ((⟨hne, h⟩ | ⟨hne, h⟩) | ⟨s, t, ⟨a, rfl⟩, ⟨b, rfl⟩, rfl⟩)
    · exact ⟨hne, List.infix_append_of_infix_left h⟩
    · refine ⟨hne, ?_⟩
      have : A ++ x :: B = (A ++ [x]) ++ B := by simp
      rw [this]; exact List.infix_append_of_infix_right h
    · refine ⟨by simp, a, b, by simp⟩

lemma disj {A B : List β} {x : β} (hA : x ∉ A) (hB : x ∉ B) :
    Disjoint (substrs A ∪ substrs B) (Sh A B x) := by
  rw [Set.disjoint_left]
  rintro U hU ⟨s, t, -, -, rfl⟩
  rcases hU with hU | hU
  · exact not_mem_of_substr hA hU (by simp)
  · exact not_mem_of_substr hB hU (by simp)

lemma Sh_ncard {A B : List β} {x : β} (hA : x ∉ A) (hB : x ∉ B) :
    (Sh A B x).ncard = (A.length + 1) * (B.length + 1) := by
  classical
  have hEq : Sh A B x = ↑((Finset.range (A.length + 1) ×ˢ Finset.range (B.length + 1)).image
      (fun ij : ℕ × ℕ => A.drop ij.1 ++ x :: B.take ij.2)) := by
    ext U
    simp only [Sh, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨s, t, hs, ht, rfl⟩
      refine ⟨A.length - s.length, t.length, ⟨by omega, ?_⟩, ?_⟩
      · have := ht.length_le; omega
      · rw [← List.suffix_iff_eq_drop.1 hs, ← List.prefix_iff_eq_take.1 ht]
    · rintro ⟨i, j, -, rfl⟩
      exact ⟨_, _, List.drop_suffix _ _, List.take_prefix _ _, rfl⟩
  rw [hEq, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_product,
    Finset.card_range, Finset.card_range]
  rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hij hij'
  have hx1 : x ∉ A.drop i := fun h => hA ((List.drop_sublist _ _).subset h)
  have hx2 : x ∉ B.take j := fun h => hB ((List.take_sublist _ _).subset h)
  obtain ⟨h1, -, h2⟩ := (List.append_cons_inj_of_notMem hx1 hx2).1 h
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  simp only [List.length_drop, List.length_take] at l1 l2
  simp only [Prod.mk.injEq]
  constructor
  · omega
  · omega

theorem main (A B : List β) (sharp : β) (hA : sharp ∉ A) (hB : sharp ∉ B) :
    ((substrs A ∩ substrs B).ncard : ℤ) =
      distinctCount A + distinctCount B + (A.length + 1) * (B.length + 1) -
        distinctCount (A ++ sharp :: B) := by
  have hfA := substrs_finite A
  have hfB := substrs_finite B
  have h1 : distinctCount (A ++ sharp :: B) =
      (substrs A ∪ substrs B).ncard + (Sh A B sharp).ncard := by
    have hfS : (Sh A B sharp).Finite := (substrs_finite (A ++ sharp :: B)).subset
      (by rw [substrs_eq hA hB]; exact Set.subset_union_right)
    unfold distinctCount
    rw [substrs_eq hA hB, Set.ncard_union_eq (disj hA hB) (hfA.union hfB) hfS]
  have h2 := Set.ncard_union_add_ncard_inter (substrs A) (substrs B) hfA hfB
  rw [h1, Sh_ncard hA hB]
  unfold distinctCount
  push_cast
  have h2' : ((substrs A ∪ substrs B).ncard : ℤ) + ((substrs A ∩ substrs B).ncard : ℤ) =
      (substrs A).ncard + (substrs B).ncard := by exact_mod_cast h2
  linarith

end SLH98

open SqrtLogHier.Main in
theorem solution {β : Type} (A B : List β) (sharp : β) (hA : sharp ∉ A) (hB : sharp ∉ B) :
    ((substrs A ∩ substrs B).ncard : ℤ) =
      distinctCount A + distinctCount B + (A.length + 1) * (B.length + 1) -
        distinctCount (A ++ sharp :: B) :=
  SLH98.main A B sharp hA hB

#print axioms solution
