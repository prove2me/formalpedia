-- Prove2me | solution 1 for CentralStrQ.lemma_9_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:35:20.541169+00:00
-- url     : https://prove2.me/submissions/44b75533-4f68-4eeb-9041-e50e92f6b8fa

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CSQF11
open CentralStrQ
section Lex
variable {α : Type} [LinearOrder α]
@[simp] theorem lcp_nil_left (Y : List α) : lcp [] Y = 0 := by cases Y <;> rfl
@[simp] theorem lcp_nil_right (X : List α) : lcp X [] = 0 := by cases X <;> rfl
theorem lcp_cons_cons (a b : α) (as bs : List α) :
    lcp (a :: as) (b :: bs) = if a = b then lcp as bs + 1 else 0 := rfl
theorem lcp_comm : ∀ (X Y : List α), lcp X Y = lcp Y X
  | [], Y => by simp
  | a :: as, [] => by simp
  | a :: as, b :: bs => by
    simp only [lcp_cons_cons, lcp_comm as bs]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
theorem lcp_le_length_left : ∀ (X Y : List α), lcp X Y ≤ X.length
  | [], Y => by simp
  | a :: as, [] => by simp
  | a :: as, b :: bs => by
    rw [lcp_cons_cons]; split_ifs
    · have := lcp_le_length_left as bs; simp; omega
    · simp
theorem lcp_le_length_right (X Y : List α) : lcp X Y ≤ Y.length := by
  rw [lcp_comm]; exact lcp_le_length_left Y X
@[simp] theorem lcp_self : ∀ (X : List α), lcp X X = X.length
  | [] => by simp
  | a :: as => by simp [lcp_cons_cons, lcp_self as]
theorem le_lcp_iff : ∀ (X Y : List α) (k : ℕ),
    k ≤ lcp X Y ↔ k ≤ X.length ∧ k ≤ Y.length ∧ X.take k = Y.take k
  | [], Y, k => by simp; intro h; subst h; simp
  | a :: as, [], k => by simp; intro h; subst h; simp
  | a :: as, b :: bs, 0 => by simp
  | a :: as, b :: bs, k + 1 => by
    rw [lcp_cons_cons]
    by_cases h : a = b
    · subst h; simp [le_lcp_iff as bs k]
    · simp [h]
theorem take_lcp (X Y : List α) : X.take (lcp X Y) = Y.take (lcp X Y) :=
  ((le_lcp_iff X Y _).1 le_rfl).2.2
theorem lcp_eq_length_left_iff (X Y : List α) : lcp X Y = X.length ↔ X <+: Y := by
  constructor
  · intro h
    have := ((le_lcp_iff X Y X.length).1 (by omega))
    rw [List.take_length] at this
    rw [this.2.2]; exact List.take_prefix _ _
  · intro h
    apply le_antisymm (lcp_le_length_left X Y)
    rw [le_lcp_iff]
    refine ⟨le_rfl, h.length_le, ?_⟩
    obtain ⟨t, rfl⟩ := h; simp
theorem lcp_eq_length_right_iff (X Y : List α) : lcp X Y = Y.length ↔ Y <+: X := by
  rw [lcp_comm]; exact lcp_eq_length_left_iff Y X
theorem cons_le_cons' {a b : α} {as bs : List α} :
    a :: as ≤ b :: bs ↔ a < b ∨ a = b ∧ as ≤ bs := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, List.cons_lt_cons_iff]
  constructor
  · rintro ((h | ⟨rfl, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl h⟩
    · cases h; exact Or.inr ⟨rfl, Or.inr rfl⟩
  · rintro (h | ⟨rfl, h | rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨rfl, h⟩)
    · exact Or.inr rfl
theorem nil_le' (X : List α) : ([] : List α) ≤ X := by
  cases X with
  | nil => exact le_rfl
  | cons a as => exact le_of_lt (List.nil_lt_cons a as)
theorem prefix_le : ∀ {X Y : List α}, X <+: Y → X ≤ Y
  | [], Y, _ => nil_le' Y
  | a :: as, [], h => absurd h.length_le (by simp)
  | a :: as, b :: bs, h => by
    rw [List.cons_prefix_cons] at h
    rw [cons_le_cons']; exact Or.inr ⟨h.1, prefix_le h.2⟩
theorem lcp_lt_length_right_of_lt {X Y : List α} (h : X < Y) : lcp X Y < Y.length := by
  rcases lt_or_eq_of_le (lcp_le_length_right X Y) with h' | h'
  · exact h'
  · exact absurd h (not_lt.2 (prefix_le ((lcp_eq_length_right_iff X Y).1 h')))
theorem lcp_triple : ∀ {X Y Z : List α}, X ≤ Y → Y ≤ Z → lcp X Z = min (lcp X Y) (lcp Y Z)
  | [], Y, Z, _, _ => by simp
  | a :: as, [], Z, h, _ => absurd h (not_le.2 (List.nil_lt_cons a as))
  | a :: as, b :: bs, [], _, h => absurd h (not_le.2 (List.nil_lt_cons b bs))
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    rw [cons_le_cons'] at h1 h2
    simp only [lcp_cons_cons]
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rw [if_neg (ne_of_lt h1)]
      rcases h2 with h2 | ⟨rfl, _⟩
      · rw [if_neg (ne_of_lt (h1.trans h2))]; simp
      · rw [if_neg (ne_of_lt h1)]; simp
    · rcases h2 with h2 | ⟨rfl, h2⟩
      · rw [if_neg (ne_of_lt h2)]; simp [ne_of_lt h2]
      · simp [lcp_triple h1 h2]
theorem lcp_le_of_le_of_le {X Y Z : List α} (h1 : X ≤ Y) (h2 : Y ≤ Z) : lcp X Z ≤ lcp Y Z := by
  rw [lcp_triple h1 h2]; exact min_le_right _ _
theorem lcp_le_of_le_of_le' {X Y Z : List α} (h1 : X ≤ Y) (h2 : Y ≤ Z) : lcp X Z ≤ lcp X Y := by
  rw [lcp_triple h1 h2]; exact min_le_left _ _
end Lex
section SA
variable {α : Type} [LinearOrder α]
theorem suffix_length (T : List α) (j : ℕ) : (suffix T j).length = T.length - (j - 1) := by
  simp [suffix]
theorem suffix_cons (T : List α) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ T.length) :
    suffix T j = T[j - 1]'(by omega) :: suffix T (j + 1) := by
  unfold suffix
  rw [List.drop_eq_getElem_cons (by omega)]
  congr 2; omega
theorem suffix_eq_nil (T : List α) {j : ℕ} (h : T.length < j) : suffix T j = [] := by
  unfold suffix; simp; omega
theorem suffix_ne_nil (T : List α) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ T.length) : suffix T j ≠ [] := by
  rw [suffix_cons T h1 h2]; simp
theorem suffix_inj {T : List α} {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ T.length + 1) (hj : 1 ≤ j)
    (hj' : j ≤ T.length + 1) (h : suffix T i = suffix T j) : i = j := by
  have := congrArg List.length h; simp only [suffix_length] at this; omega
theorem LCE_def (T : List α) (i j : ℕ) : LCE T i j = lcp (suffix T i) (suffix T j) := rfl
theorem LCE_comm (T : List α) (i j : ℕ) : LCE T i j = LCE T j i := lcp_comm _ _
theorem LCE_cons (T : List α) {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ T.length) (hj : 1 ≤ j)
    (hj' : j ≤ T.length) :
    LCE T i j = if T[i - 1]'(by omega) = T[j - 1]'(by omega) then LCE T (i + 1) (j + 1) + 1
      else 0 := by
  rw [LCE_def, suffix_cons T hi hi', suffix_cons T hj hj', lcp_cons_cons]; rfl
theorem LCE_succ (T : List α) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : 1 ≤ LCE T i j) :
    LCE T (i + 1) (j + 1) = LCE T i j - 1 := by
  have hi' : i ≤ T.length := by
    by_contra hc; rw [LCE_def, suffix_eq_nil T (by omega)] at h; simp at h
  have hj' : j ≤ T.length := by
    by_contra hc; rw [LCE_def, suffix_eq_nil T (j := j) (by omega)] at h; simp at h
  rw [LCE_cons T hi hi' hj hj'] at h ⊢
  split_ifs at h ⊢ <;> simp_all
theorem LCE_le (T : List α) (i j : ℕ) : LCE T i j ≤ T.length - (j - 1) := by
  rw [LCE_def, ← suffix_length]; exact lcp_le_length_right _ _
theorem rangeBeg_suffix (T : List α) (j : ℕ) :
    rangeBeg (suffix T j) T = ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).card :=
  rfl
theorem ISA_eq (T : List α) (j : ℕ) :
    ISA T j = 1 + ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).card := rfl
theorem one_le_ISA (T : List α) (j : ℕ) : 1 ≤ ISA T j := by rw [ISA_eq]; omega
theorem ISA_le (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) : ISA T j ≤ T.length := by
  rw [ISA_eq]
  have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) ⊆
      (Finset.Icc 1 T.length).erase j := by
    intro p hp; simp only [Finset.mem_filter] at hp
    refine Finset.mem_erase.2 ⟨?_, hp.1⟩
    rintro rfl; exact lt_irrefl _ hp.2
  have h2 := Finset.card_le_card this
  rw [Finset.card_erase_of_mem hj] at h2; simp at h2 hj; omega
theorem ISA_mem (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    ISA T j ∈ Finset.Icc 1 T.length :=
  Finset.mem_Icc.2 ⟨one_le_ISA T j, ISA_le T hj⟩
theorem ISA_lt_ISA (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (h : suffix T i < suffix T j) : ISA T i < ISA T j := by
  rw [ISA_eq, ISA_eq]
  have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T i) ⊂
      ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_filter.2 ⟨hi, h⟩, ?_⟩
      simp
    · intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.trans h⟩
  have := Finset.card_lt_card this; omega
theorem ISA_lt_iff (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hj : j ∈ Finset.Icc 1 T.length) : ISA T i < ISA T j ↔ suffix T i < suffix T j := by
  refine ⟨fun h => ?_, ISA_lt_ISA T hi⟩
  rcases lt_trichotomy (suffix T i) (suffix T j) with h' | h' | h'
  · exact h'
  · simp at hi hj
    have := suffix_inj (by omega) (by omega) (by omega) (by omega) h'; subst this
    exact absurd h (lt_irrefl _)
  · exact absurd (ISA_lt_ISA T hj h') (by omega)
theorem ISA_le_iff (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hj : j ∈ Finset.Icc 1 T.length) : ISA T i ≤ ISA T j ↔ suffix T i ≤ suffix T j := by
  rw [← not_lt, ← not_lt, ISA_lt_iff T hj hi]
theorem ISA_inj (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hj : j ∈ Finset.Icc 1 T.length) (h : ISA T i = ISA T j) : i = j := by
  have h1 := (ISA_le_iff T hi hj).1 h.le
  have h2 := (ISA_le_iff T hj hi).1 h.ge
  simp at hi hj
  exact suffix_inj (by omega) (by omega) (by omega) (by omega) (le_antisymm h1 h2)
theorem ISA_surj (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    ∃ j ∈ Finset.Icc 1 T.length, ISA T j = i := by
  have hsub : (Finset.Icc 1 T.length).image (ISA T) ⊆ Finset.Icc 1 T.length := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx; exact ISA_mem T hj
  have hcard : ((Finset.Icc 1 T.length).image (ISA T)).card = (Finset.Icc 1 T.length).card :=
    Finset.card_image_of_injOn (fun a ha b hb h => ISA_inj T ha hb h)
  have := Finset.eq_of_subset_of_card_le hsub hcard.ge
  rw [← this] at hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
  exact ⟨j, hj, rfl⟩
theorem SA_spec (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    SA T i ∈ Finset.Icc 1 T.length ∧ ISA T (SA T i) = i := by
  obtain ⟨j, hj, hji⟩ := ISA_surj T hi
  have hsome : ((List.range' 1 T.length).find? fun j => ISA T j == i).isSome := by
    rw [List.find?_isSome]
    refine ⟨j, ?_, by simp [hji]⟩
    simp [List.mem_range'] at hj ⊢; exact ⟨j - 1, by omega, by omega⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
  have h1 := List.find?_some hx
  have h2 := List.mem_of_find?_eq_some hx
  unfold SA; rw [hx]
  simp [List.mem_range'] at h1 h2 ⊢
  exact ⟨⟨by omega, by omega⟩, h1⟩
theorem SA_mem (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    SA T i ∈ Finset.Icc 1 T.length := (SA_spec T hi).1
theorem ISA_SA (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) : ISA T (SA T i) = i :=
  (SA_spec T hi).2
theorem SA_ISA (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) : SA T (ISA T j) = j :=
  ISA_inj T (SA_mem T (ISA_mem T hj)) hj (ISA_SA T (ISA_mem T hj))
theorem SA_lt_iff (T : List α) {i i' : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hi' : i' ∈ Finset.Icc 1 T.length) : i < i' ↔ suffix T (SA T i) < suffix T (SA T i') := by
  rw [← ISA_lt_iff T (SA_mem T hi) (SA_mem T hi'), ISA_SA T hi, ISA_SA T hi']
theorem SA_inj (T : List α) {i i' : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hi' : i' ∈ Finset.Icc 1 T.length) (h : SA T i = SA T i') : i = i' := by
  rw [← ISA_SA T hi, ← ISA_SA T hi', h]
theorem ISA_eq_one_iff (T : List α) (j : ℕ) :
    ISA T j = 1 ↔ ∀ p ∈ Finset.Icc 1 T.length, ¬ suffix T p < suffix T j := by
  rw [ISA_eq]
  constructor
  · intro h p hp hlt
    have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this hp hlt
  · intro h
    have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) = ∅ :=
      Finset.filter_eq_empty_iff.2 h
    rw [this]; simp
def phi (T : List α) (j : ℕ) : ℕ := SA T (ISA T j - 1)
theorem PLCP_eq (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    PLCP T j = if ISA T j = 1 then 0 else LCE T (phi T j) j := by
  unfold PLCP LCP phi
  have := one_le_ISA T j
  by_cases h : ISA T j = 1
  · simp [h]
  · rw [if_neg (by omega), if_neg h, SA_ISA T hj]
theorem phi_spec (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) (h : ISA T j ≠ 1) :
    phi T j ∈ Finset.Icc 1 T.length ∧ suffix T (phi T j) < suffix T j ∧
      ∀ p ∈ Finset.Icc 1 T.length, suffix T p < suffix T j → suffix T p ≤ suffix T (phi T j) := by
  have h1 := one_le_ISA T j
  have h2 := ISA_le T hj
  have hm : ISA T j - 1 ∈ Finset.Icc 1 T.length := by simp; omega
  have hpm := SA_mem T hm
  refine ⟨hpm, ?_, ?_⟩
  · rw [phi, ← ISA_lt_iff T hpm hj, ISA_SA T hm]; omega
  · intro p hp hlt
    rw [phi, ← ISA_le_iff T hp hpm, ISA_SA T hm]
    have := (ISA_lt_iff T hp hj).2 hlt; omega
theorem phi_eq_of_pred (T : List α) {j p : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (hp : p ∈ Finset.Icc 1 T.length) (hlt : suffix T p < suffix T j)
    (hmax : ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T j → suffix T q ≤ suffix T p) :
    ISA T j ≠ 1 ∧ phi T j = p := by
  have hne : ISA T j ≠ 1 := fun h => (ISA_eq_one_iff T j).1 h p hp hlt
  obtain ⟨h1, h2, h3⟩ := phi_spec T hj hne
  refine ⟨hne, ?_⟩
  have e := le_antisymm (hmax _ h1 h2) (h3 p hp hlt)
  simp at h1 hp
  exact suffix_inj (by omega) (by omega) (by omega) (by omega) e
theorem PLCP_eq_of_pred (T : List α) {j p : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (hp : p ∈ Finset.Icc 1 T.length) (hlt : suffix T p < suffix T j)
    (hmax : ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T j → suffix T q ≤ suffix T p) :
    PLCP T j = LCE T p j := by
  obtain ⟨hne, he⟩ := phi_eq_of_pred T hj hp hlt hmax
  rw [PLCP_eq T hj, if_neg hne, he]
theorem PLCP_eq_zero_of_ISA_one (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (h : ISA T j = 1) : PLCP T j = 0 := by
  rw [PLCP_eq T hj, if_pos h]
theorem LCE_le_PLCP (T : List α) {j p : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (hp : p ∈ Finset.Icc 1 T.length) (hlt : suffix T p < suffix T j) :
    LCE T p j ≤ PLCP T j := by
  have hne : ISA T j ≠ 1 := fun h => (ISA_eq_one_iff T j).1 h p hp hlt
  obtain ⟨_, h2, h3⟩ := phi_spec T hj hne
  rw [PLCP_eq T hj, if_neg hne]
  exact lcp_le_of_le_of_le (h3 p hp hlt) (le_of_lt h2)
theorem PLCP_eq_sup (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    PLCP T j = ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).sup
      (fun p => LCE T p j) := by
  apply le_antisymm
  · by_cases h : ISA T j = 1
    · rw [PLCP_eq_zero_of_ISA_one T hj h]; exact Nat.zero_le _
    · obtain ⟨h1, h2, _⟩ := phi_spec T hj h
      rw [PLCP_eq T hj, if_neg h]
      exact Finset.le_sup (f := fun p => LCE T p j) (Finset.mem_filter.2 ⟨h1, h2⟩)
  · apply Finset.sup_le
    intro p hp; simp only [Finset.mem_filter] at hp
    exact LCE_le_PLCP T hj hp.1 hp.2
theorem PLCP_add_le (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    j + PLCP T j ≤ T.length := by
  by_cases h : ISA T j = 1
  · rw [PLCP_eq_zero_of_ISA_one T hj h]; simp at hj; omega
  · obtain ⟨_, h2, _⟩ := phi_spec T hj h
    rw [PLCP_eq T hj, if_neg h]
    have := lcp_lt_length_right_of_lt h2
    rw [suffix_length] at this; rw [LCE_def]; simp at hj; omega
end SA
section Gen
variable {α : Type} [LinearOrder α]
theorem append_lt_append_left_iff : ∀ (X : List α) {A B : List α}, X ++ A < X ++ B ↔ A < B
  | [], _, _ => Iff.rfl
  | x :: X, A, B => by
    simp only [List.cons_append, List.cons_lt_cons_iff, lt_irrefl, false_or, true_and]
    exact append_lt_append_left_iff X
theorem lcp_append_left : ∀ (X A B : List α), lcp (X ++ A) (X ++ B) = X.length + lcp A B
  | [], A, B => by simp
  | x :: X, A, B => by
    simp only [List.cons_append, lcp_cons_cons, if_true, lcp_append_left X A B, List.length_cons]
    omega
theorem prefix_of_le_of_le {D Y Z : List α} (h1 : D ≤ Y) (h2 : Y ≤ Z) (h : D <+: Z) : D <+: Y := by
  have e := lcp_triple h1 h2
  rw [(lcp_eq_length_left_iff D Z).2 h] at e
  have := lcp_le_length_left D Y
  exact (lcp_eq_length_left_iff D Y).1 (by omega)
theorem suffix_add (T : List α) {x : ℕ} (hx : 1 ≤ x) (t : ℕ) :
    suffix T (x + t) = (suffix T x).drop t := by
  unfold suffix; rw [List.drop_drop]; congr 1; omega
theorem factor_eq_take (T : List α) (x m : ℕ) : factor T x (x + m) = (suffix T x).take m := by
  unfold factor suffix; congr 1; omega
theorem factor_append (T : List α) {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    factor T a b ++ factor T b c = factor T a c := by
  unfold factor
  have : c - a = (b - a) + (c - b) := by omega
  rw [this, List.take_add, List.drop_drop]
  congr 3; omega
theorem factor_length (T : List α) (a b : ℕ) :
    (factor T a b).length = min (b - a) (T.length - (a - 1)) := by
  simp [factor]
theorem window_eq (T : List α) {D : List α} {q : ℕ} (hq : 1 ≤ q) (hD : D <+: suffix T q)
    {t m : ℕ} (htm : t + m ≤ D.length) :
    factor T (q + t) (q + t + m) = (D.take (t + m)).drop t := by
  have e : (suffix T q).take (t + m) = D.take (t + m) := by
    obtain ⟨u, hu⟩ := hD; rw [← hu, List.take_append_of_le_length htm]
  rw [factor_eq_take, suffix_add T hq, List.take_drop, e]
theorem occ_shift (T : List α) {q q' δ : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hl : δ ≤ (suffix T q).length) (hl' : δ ≤ (suffix T q').length)
    (he : (suffix T q).take δ = (suffix T q').take δ) :
    LCE T q q' = δ + LCE T (q + δ) (q' + δ) ∧
      (suffix T q < suffix T q' ↔ suffix T (q + δ) < suffix T (q' + δ)) := by
  have e1 : suffix T q = (suffix T q).take δ ++ suffix T (q + δ) := by
    rw [suffix_add T hq, List.take_append_drop]
  have e2 : suffix T q' = (suffix T q).take δ ++ suffix T (q' + δ) := by
    rw [he, suffix_add T hq', List.take_append_drop]
  have hlen : ((suffix T q).take δ).length = δ := by simp; omega
  constructor
  · rw [LCE_def, LCE_def, e1, e2, lcp_append_left, hlen]
  · conv_lhs => rw [e1, e2]
    exact append_lt_append_left_iff _
end Gen
section L99
set_option linter.unusedSectionVars false
variable {α : Type} [LinearOrder α]

theorem occ_suffix (T : List α) {X : List α} (hX : X <:+: T) (hne : X ≠ []) :
    ∃ s ∈ Finset.Icc 1 T.length, X <+: suffix T s := by
  obtain ⟨u, v, huv⟩ := hX
  refine ⟨u.length + 1, ?_, ?_⟩
  · have := congrArg List.length huv
    simp only [List.length_append] at this
    have : 0 < X.length := List.length_pos_iff.2 hne
    simp only [Finset.mem_Icc]; omega
  · unfold suffix
    rw [← huv, show u.length + 1 - 1 = u.length by omega, List.append_assoc, List.drop_left]
    exact List.prefix_append _ _

theorem suffix_infix (T : List α) (s : ℕ) : suffix T s <:+: T :=
  (List.drop_suffix _ _).isInfix

theorem exists_min_occ (T : List α) {X : List α} (hX : X <:+: T) (hne : X ≠ []) :
    ∃ m ∈ Finset.Icc 1 T.length, X <+: suffix T m ∧
      ∀ s ∈ Finset.Icc 1 T.length, X <+: suffix T s → suffix T m ≤ suffix T s := by
  obtain ⟨s0, hs0, hp0⟩ := occ_suffix T hX hne
  have hF : ((Finset.Icc 1 T.length).filter fun s => X <+: suffix T s).Nonempty :=
    ⟨s0, Finset.mem_filter.2 ⟨hs0, hp0⟩⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ (fun s => suffix T s) hF
  rw [Finset.mem_filter] at hm
  exact ⟨m, hm.1, hm.2, fun s hs hps => hmin s (Finset.mem_filter.2 ⟨hs, hps⟩)⟩

theorem ISA_min_occ (T : List α) {X : List α} {m : ℕ} (_hm : m ∈ Finset.Icc 1 T.length)
    (hXm : X <+: suffix T m)
    (hmin : ∀ s ∈ Finset.Icc 1 T.length, X <+: suffix T s → suffix T m ≤ suffix T s) :
    ISA T m = rangeBeg X T + 1 := by
  rw [ISA_eq, rangeBeg, add_comm]
  congr 2
  apply Finset.filter_congr
  intro p hp
  constructor
  · intro h
    by_contra h'
    rw [not_lt] at h'
    have := prefix_of_le_of_le h' (le_of_lt h) hXm
    exact absurd (hmin p hp this) (not_le.2 h)
  · intro h
    exact lt_of_lt_of_le h (prefix_le hXm)

theorem LCP_rangeBeg (T : List α) {X : List α} {m : ℕ} (hm : m ∈ Finset.Icc 1 T.length)
    (hXm : X <+: suffix T m)
    (hmin : ∀ s ∈ Finset.Icc 1 T.length, X <+: suffix T s → suffix T m ≤ suffix T s) :
    LCP T (rangeBeg X T + 1) = PLCP T m := by
  rw [PLCP, ISA_min_occ T hm hXm hmin]

theorem no_suffix_eq (T : List α)
    (hT : ∀ i ∈ Finset.Ico 1 T.length, T[i - 1]? ≠ T[T.length - 1]?) (Y : List α) (c : α)
    (hYc : Y ++ [c] <:+: T) : ∀ s ∈ Finset.Icc 1 T.length, suffix T s ≠ Y := by
  intro s hs he
  rw [Finset.mem_Icc] at hs
  obtain ⟨u, v, huv⟩ := hYc
  have hlen := congrArg List.length huv
  simp only [List.length_append, List.length_singleton] at hlen
  have hsl : (suffix T s).length = T.length - (s - 1) := by simp [suffix]
  rw [he] at hsl
  have hYpos : 0 < Y.length := by omega
  have h1 : T[u.length + Y.length - 1]? = Y[Y.length - 1]? := by
    rw [← huv]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega), show u.length + Y.length - 1 - u.length =
      Y.length - 1 by omega, List.getElem?_append_left (by omega)]
  have h2 : T[T.length - 1]? = Y[Y.length - 1]? := by
    rw [← he]; unfold suffix
    rw [List.getElem?_drop, List.length_drop]; congr 1; omega
  exact hT (u.length + Y.length) (by rw [Finset.mem_Ico]; omega)
    (by rw [show u.length + Y.length - 1 = u.length + Y.length - 1 from rfl, h1, h2])

theorem lemma99 (T : List α)
    (hT : ∀ i ∈ Finset.Ico 1 T.length, T[i - 1]? ≠ T[T.length - 1]?) (Y : List α) (c : α)
    (hYc : Y ++ [c] <:+: T) :
    ((¬ ∃ c' < c, Y ++ [c'] <:+: T) →
        LCP T (rangeBeg (Y ++ [c]) T + 1) = LCP T (rangeBeg Y T + 1)) ∧
      ((∃ c' < c, Y ++ [c'] <:+: T) → LCP T (rangeBeg (Y ++ [c]) T + 1) = Y.length) := by
  obtain ⟨mc, hmc, hpc, hminc⟩ := exists_min_occ T hYc (by simp)
  have hYcY : Y <+: Y ++ [c] := List.prefix_append _ _
  rw [LCP_rangeBeg T hmc hpc hminc]
  constructor
  · intro hno
    by_cases hY : Y = []
    · subst hY
      have hmY : ∀ s ∈ Finset.Icc 1 T.length, suffix T mc ≤ suffix T s := by
        intro s hs
        have hsne := suffix_ne_nil T (Finset.mem_Icc.1 hs).1 (Finset.mem_Icc.1 hs).2
        obtain ⟨c'', r, hr⟩ := List.exists_cons_of_ne_nil hsne
        obtain ⟨r2, hr2⟩ := hpc
        rcases lt_trichotomy c'' c with h | h | h
        · have hpre : [c''] <+: suffix T s := by rw [hr]; simp
          exact absurd ⟨c'', h, by simpa using hpre.isInfix.trans (suffix_infix T s)⟩ hno
        · subst h
          exact hminc s hs (by rw [hr]; simp)
        · rw [hr, ← hr2]; simp only [List.nil_append, List.singleton_append]
          exact le_of_lt (List.cons_lt_cons_iff.2 (Or.inl h))
      have : LCP T (rangeBeg [] T + 1) = PLCP T mc :=
        LCP_rangeBeg T hmc (List.nil_prefix) (fun s hs _ => hmY s hs)
      rw [this]
    · obtain ⟨mY, hmY, hpY, hminY⟩ := exists_min_occ T (hYcY.isInfix.trans hYc) hY
      rw [LCP_rangeBeg T hmY hpY hminY]
      have hne := no_suffix_eq T hT Y c hYc mY hmY
      obtain ⟨r, hr⟩ := hpY
      have hrne : r ≠ [] := by rintro rfl; simp at hr; exact hne hr.symm
      obtain ⟨c'', r', hr'⟩ := List.exists_cons_of_ne_nil hrne
      subst hr'
      have hocc : Y ++ [c''] <:+: T := by
        have : Y ++ [c''] <+: suffix T mY := by rw [← hr]; simp
        exact this.isInfix.trans (suffix_infix T mY)
      have hcc : c ≤ c'' := by
        by_contra h; exact hno ⟨c'', not_le.1 h, hocc⟩
      have h1 : suffix T mY ≤ suffix T mc := hminY mc hmc (hYcY.trans hpc)
      have hceq : c'' = c := by
        rcases lt_or_eq_of_le hcc with h | h
        · exfalso
          obtain ⟨r2, hr2⟩ := hpc
          rw [← hr, ← hr2] at h1
          simp only [List.append_assoc, List.singleton_append] at h1
          exact absurd h1 (not_le.2 ((append_lt_append_left_iff Y).2
            (List.cons_lt_cons_iff.2 (Or.inl h))))
        · exact h.symm
      subst hceq
      have h2 : suffix T mc ≤ suffix T mY := hminc mY hmY (by rw [← hr]; simp)
      have := suffix_inj (Finset.mem_Icc.1 hmc).1 (by have := (Finset.mem_Icc.1 hmc).2; omega)
        (Finset.mem_Icc.1 hmY).1 (by have := (Finset.mem_Icc.1 hmY).2; omega) (le_antisymm h2 h1)
      rw [this]
  · rintro ⟨c', hc', hocc'⟩
    obtain ⟨q, hq, hpq⟩ := occ_suffix T hocc' (by simp)
    obtain ⟨r1, hr1⟩ := hpq
    obtain ⟨r2, hr2⟩ := hpc
    have hlt : suffix T q < suffix T mc := by
      rw [← hr1, ← hr2]; simp only [List.append_assoc, List.singleton_append]
      exact (append_lt_append_left_iff Y).2 (List.cons_lt_cons_iff.2 (Or.inl hc'))
    have hLq : LCE T q mc = Y.length := by
      rw [LCE_def, ← hr1, ← hr2]; simp only [List.append_assoc, List.singleton_append]
      rw [lcp_append_left, lcp_cons_cons, if_neg (ne_of_lt hc')]; rfl
    rw [PLCP_eq_sup T hmc]
    apply le_antisymm
    · apply Finset.sup_le
      intro p hp
      rw [Finset.mem_filter] at hp
      by_contra hgt
      rw [not_le] at hgt
      have hk := (le_lcp_iff (suffix T p) (suffix T mc) (Y.length + 1)).1 (by rw [← LCE_def]; omega)
      have hpre : Y ++ [c] <+: suffix T p := by
        rw [List.prefix_iff_eq_take, List.length_append, List.length_singleton, hk.2.2, ← hr2]
        rw [List.take_append, List.take_of_length_le (by simp)]
        simp
      exact absurd (hminc p hp.1 hpre) (not_le.2 hp.2)
    · rw [← hLq]
      exact Finset.le_sup (f := fun p => LCE T p mc) (Finset.mem_filter.2 ⟨hq, hlt⟩)

end L99
end CSQF11

open CentralStrQ

theorem solution {α : Type} [LinearOrder α] (T : List α)
    (hT : ∀ i ∈ Finset.Ico 1 T.length, T[i - 1]? ≠ T[T.length - 1]?) (Y : List α) (c : α)
    (hYc : Y ++ [c] <:+: T) :
    ((¬ ∃ c' < c, Y ++ [c'] <:+: T) →
        LCP T (rangeBeg (Y ++ [c]) T + 1) = LCP T (rangeBeg Y T + 1)) ∧
      ((∃ c' < c, Y ++ [c'] <:+: T) → LCP T (rangeBeg (Y ++ [c]) T + 1) = Y.length) :=
  CSQF11.lemma99 T hT Y c hYc
