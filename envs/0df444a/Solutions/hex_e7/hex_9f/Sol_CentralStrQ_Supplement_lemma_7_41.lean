-- Prove2me | solution 1 for CentralStrQ.Supplement.lemma_7_41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:48.660513+00:00
-- url     : https://prove2.me/submissions/0ba4cd64-4cd3-44f4-aa7b-802fef800592

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_40.hex_51.Def_CentralStrQ_PLCPBitvector
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CentralStrQ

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

section PLCPProps
variable {α : Type} [LinearOrder α]

theorem pred_extend (T : List α) {p j : ℕ} (hp2 : 2 ≤ p) (hpn : p ≤ T.length) (hj2 : 2 ≤ j)
    (hjn : j ≤ T.length) (hlt : suffix T p < suffix T j)
    (hmax : ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T j → suffix T q ≤ suffix T p)
    (hc : T[p - 2]? = T[j - 2]?) :
    suffix T (p - 1) < suffix T (j - 1) ∧
      (∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T (j - 1) → suffix T q ≤ suffix T (p - 1)) ∧
      PLCP T (j - 1) = PLCP T j + 1 := by
  have ep := suffix_cons T (j := p - 1) (by omega) (by omega)
  have ej := suffix_cons T (j := j - 1) (by omega) (by omega)
  rw [show p - 1 + 1 = p by omega] at ep
  rw [show j - 1 + 1 = j by omega] at ej
  have hc' : T[p - 1 - 1]'(by omega) = T[j - 1 - 1]'(by omega) := by
    have h1 : T[p - 1 - 1]? = T[j - 1 - 1]? := by
      rwa [show p - 1 - 1 = p - 2 by omega, show j - 1 - 1 = j - 2 by omega]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  have hlt' : suffix T (p - 1) < suffix T (j - 1) := by
    rw [ep, ej, List.cons_lt_cons_iff]; exact Or.inr ⟨hc', hlt⟩
  have hmax' : ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T (j - 1) →
      suffix T q ≤ suffix T (p - 1) := by
    intro q hq hqlt
    have hq' := Finset.mem_Icc.1 hq
    have eq := suffix_cons T (j := q) hq'.1 hq'.2
    rw [eq, ej, List.cons_lt_cons_iff] at hqlt
    rw [eq, ep, cons_le_cons']
    rcases hqlt with h | ⟨h1, h2⟩
    · exact Or.inl (by rw [hc']; exact h)
    · refine Or.inr ⟨by rw [hc']; exact h1, ?_⟩
      by_cases hqn : q + 1 ≤ T.length
      · exact hmax (q + 1) (by simp; omega) h2
      · rw [suffix_eq_nil T (by omega)]; exact nil_le' _
  refine ⟨hlt', hmax', ?_⟩
  rw [PLCP_eq_of_pred T (by simp; omega) (by simp; omega) hlt' hmax',
    PLCP_eq_of_pred T (by simp; omega) (by simp; omega) hlt hmax,
    LCE_cons T (by omega) (by omega) (by omega) (by omega), if_pos hc',
    show p - 1 + 1 = p by omega, show j - 1 + 1 = j by omega]

theorem PLCP_pred_le (T : List α) {j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ T.length) :
    PLCP T (j - 1) ≤ PLCP T j + 1 := by
  have hj' : j - 1 ∈ Finset.Icc 1 T.length := by simp; omega
  by_cases h : ISA T (j - 1) = 1
  · rw [PLCP_eq_zero_of_ISA_one T hj' h]; omega
  obtain ⟨hp, hlt, _⟩ := phi_spec T hj' h
  set p := phi T (j - 1) with hpdef
  rw [PLCP_eq T hj', if_neg h, ← hpdef]
  by_cases h0 : LCE T p (j - 1) ≤ 1
  · omega
  have hp' := Finset.mem_Icc.1 hp
  have hs := LCE_succ T (i := p) (j := j - 1) hp'.1 (by omega) (by omega)
  rw [show j - 1 + 1 = j by omega] at hs
  have hpn : p + 1 ≤ T.length := by
    by_contra hc
    rw [LCE_def, suffix_eq_nil T (j := p + 1) (by omega)] at hs; simp at hs; omega
  have ep := suffix_cons T (j := p) hp'.1 hp'.2
  have ej := suffix_cons T (j := j - 1) (by omega) (by omega)
  rw [show j - 1 + 1 = j by omega] at ej
  have hhead : T[p - 1]'(by omega) = T[j - 1 - 1]'(by omega) := by
    have := LCE_cons T (i := p) (j := j - 1) hp'.1 hp'.2 (by omega) (by omega)
    split_ifs at this with hh
    · exact hh
    · omega
  have hlt2 : suffix T (p + 1) < suffix T j := by
    rw [ep, ej, List.cons_lt_cons_iff] at hlt
    rcases hlt with hh | hh
    · exact absurd hhead (ne_of_lt hh)
    · exact hh.2
  have := LCE_le_PLCP T (j := j) (p := p + 1) (by simp; omega) (by simp; omega) hlt2
  omega

theorem mark_strictMono (T : List α) {j j' : ℕ} (hj : 1 ≤ j) (hjj : j < j') (hj' : j' ≤ T.length) :
    2 * j + PLCP T j < 2 * j' + PLCP T j' := by
  induction j' with
  | zero => omega
  | succ k ih =>
    have h3 := PLCP_pred_le T (j := k + 1) (by omega) hj'
    rw [show k + 1 - 1 = k by omega] at h3
    rcases Nat.lt_or_ge j k with h | h
    · have := ih h (by omega); omega
    · have : j = k := by omega
      subst this; omega

theorem mark_le (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    2 * j + PLCP T j ≤ 2 * T.length := by
  have := PLCP_add_le T hj; simp at hj; omega

theorem occurrences_plcpBits (T : List α) :
    occurrences (plcpBits T) true = (List.range' 1 T.length).map fun j => 2 * j + PLCP T j := by
  have hlen : (plcpBits T).length = 2 * T.length := by simp [plcpBits]
  unfold occurrences
  rw [hlen]
  have hf : (List.range' 1 (2 * T.length)).filter (fun i => (plcpBits T)[i - 1]? = some true) =
      (List.range' 1 (2 * T.length)).filter
        (fun x => (List.range' 1 T.length).any fun j => 2 * j + PLCP T j == x) := by
    apply List.filter_congr
    intro x hx
    rw [List.mem_range'] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [show 1 + 1 * i - 1 = i by omega]; unfold plcpBits
    rw [List.getElem?_map, List.getElem?_range' (by omega), Nat.one_mul]
    simp only [Option.map_some, Option.some.injEq, Function.comp_apply]
    generalize ((List.range' 1 T.length).any fun j => 2 * j + PLCP T j == 1 + i) = b
    cases b <;> rfl
  rw [hf]
  apply List.Perm.eq_of_pairwise (le := fun a b : ℕ => a < b)
  · intro a b _ _ h1 h2; omega
  · exact (List.pairwise_lt_range' (s := 1) (n := 2 * T.length)).filter _
  · rw [List.pairwise_map]
    have := List.pairwise_lt_range' (s := 1) (n := T.length)
    refine this.imp_of_mem ?_
    intro a b ha hb hab
    rw [List.mem_range'] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨i', hi', rfl⟩ := hb
    exact mark_strictMono T (by omega) hab (by omega)
  · rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [List.mem_filter, List.mem_map, List.any_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨_, j, hj, hx⟩; exact ⟨j, hj, hx⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, j, hj, rfl⟩
        rw [List.mem_range'] at hj ⊢
        obtain ⟨i, hi, rfl⟩ := hj
        have := mark_le T (j := 1 + i) (by simp; omega)
        exact ⟨2 * (1 + i) + PLCP T (1 + i) - 1, by omega, by simp; omega⟩
    · exact ((List.pairwise_lt_range' (s := 1) (n := 2 * T.length)).filter _).imp Nat.ne_of_lt
    · rw [List.nodup_map_iff_inj_on (List.nodup_range')]
      intro a ha b hb hab
      rw [List.mem_range'] at ha hb
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨i', hi', rfl⟩ := hb
      rcases lt_trichotomy (1 + i) (1 + i') with h | h | h
      · have := mark_strictMono T (by omega) h (by omega); simp at hab; omega
      · omega
      · have := mark_strictMono T (by omega) h (by omega); simp at hab; omega

theorem count_true_plcpBits (T : List α) : (plcpBits T).count true = T.length := by
  have : (plcpBits T).count true = (occurrences (plcpBits T) true).length := by
    unfold occurrences
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    have hlen : (plcpBits T).length = 2 * T.length := by simp [plcpBits]
    rw [hlen]
    unfold plcpBits
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro x hx
    rw [List.mem_range'] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [show 1 + 1 * i - 1 = i by omega]
    rw [List.getElem?_map, List.getElem?_range' (by omega), Nat.one_mul]
    simp only [Option.map_some, Option.some.injEq, Function.comp_apply]
    generalize ((List.range' 1 T.length).any fun j => 2 * j + PLCP T j == 1 + i) = b
    cases b <;> rfl
  rw [this, occurrences_plcpBits]; simp

theorem select_plcpBits (T : List α) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ T.length) :
    select (plcpBits T) j true = ((2 * j + PLCP T j : ℕ) : ℕ∞) := by
  unfold select
  rw [dif_pos (by rw [occurrences_plcpBits]; simp; omega)]
  congr 1
  simp only [occurrences_plcpBits, List.getElem_map, List.getElem_range']
  congr 2 <;> omega

end PLCPProps

section Increase

def incZ (X : List ℕ) : List ℕ := X.map (· + 1) ++ [0]

theorem incZ_lt_iff : ∀ (X Y : List ℕ), incZ X < incZ Y ↔ X < Y
  | [], [] => by simp [incZ]
  | [], b :: bs => by
    simp only [incZ, List.map_nil, List.nil_append, List.map_cons, List.cons_append]
    constructor
    · intro _; exact List.nil_lt_cons _ _
    · intro _; rw [List.cons_lt_cons_iff]; exact Or.inl (by omega)
  | a :: as, [] => by
    simp only [incZ, List.map_nil, List.nil_append, List.map_cons, List.cons_append]
    constructor
    · intro h; rw [List.cons_lt_cons_iff] at h; omega
    · intro h; exact absurd h (List.not_lt_nil _)
  | a :: as, b :: bs => by
    have ih := incZ_lt_iff as bs
    simp only [incZ, List.map_cons, List.cons_append] at ih ⊢
    rw [List.cons_lt_cons_iff, List.cons_lt_cons_iff, ih]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (h | ⟨rfl, h2⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨rfl, h2⟩

theorem incZ_lcp : ∀ (X Y : List ℕ), X ≠ Y → lcp (incZ X) (incZ Y) = lcp X Y
  | [], [], h => absurd rfl h
  | [], b :: bs, _ => by simp [incZ, lcp_cons_cons]
  | a :: as, [], _ => by simp [incZ, lcp_cons_cons]
  | a :: as, b :: bs, h => by
    simp only [incZ, List.map_cons, List.cons_append, lcp_cons_cons]
    by_cases hab : a = b
    · subst hab
      have hne : as ≠ bs := fun e => h (by rw [e])
      have := incZ_lcp as bs hne
      simp only [incZ] at this
      simp [this]
    · simp [hab]

theorem suffix_incZ (T : List ℕ) {j : ℕ} (hj : j ≤ T.length + 1) :
    suffix (increase 1 T ++ [0]) j = incZ (suffix T j) := by
  unfold suffix incZ increase
  rw [List.drop_append_of_le_length (by simp; omega), List.map_drop]

theorem PLCP_increase (T : List ℕ) :
    (∀ j : ℕ, 1 ≤ j → j ≤ T.length → PLCP (increase 1 T ++ [0]) j = PLCP T j) ∧
    PLCP (increase 1 T ++ [0]) (T.length + 1) = 0 := by
  set T' := increase 1 T ++ [0] with hT'
  have hlen : T'.length = T.length + 1 := by simp [hT', increase]
  have hsuf : ∀ j, j ≤ T.length + 1 → suffix T' j = incZ (suffix T j) := fun j hj =>
    suffix_incZ T hj
  have hord : ∀ q j, q ∈ Finset.Icc 1 T'.length → j ∈ Finset.Icc 1 T'.length →
      (suffix T' q < suffix T' j ↔ suffix T q < suffix T j) := by
    intro q j hq hj; simp [hlen] at hq hj
    rw [hsuf q (by omega), hsuf j (by omega), incZ_lt_iff]
  have hlast : suffix T (T.length + 1) = [] := suffix_eq_nil T (by omega)
  refine ⟨?_, ?_⟩
  · intro j hj1 hjn
    have hjT : j ∈ Finset.Icc 1 T.length := by simp; omega
    have hjT' : j ∈ Finset.Icc 1 T'.length := by simp [hlen]; omega
    have hne : suffix T j ≠ [] := suffix_ne_nil T hj1 hjn
    by_cases h1 : ISA T j = 1
    · rw [PLCP_eq_zero_of_ISA_one T hjT h1]
      have hlt : suffix T (T.length + 1) < suffix T j := by
        rw [hlast]; obtain ⟨a, as, e⟩ := List.exists_cons_of_ne_nil hne; rw [e]
        exact List.nil_lt_cons _ _
      have hp : T.length + 1 ∈ Finset.Icc 1 T'.length := by simp [hlen]
      rw [PLCP_eq_of_pred T' hjT' hp ((hord _ _ hp hjT').2 hlt)]
      · rw [LCE_def, hsuf _ le_rfl, hsuf _ (by omega), incZ_lcp _ _ (by rw [hlast]; exact hne.symm),
          hlast, lcp_nil_left]
      · intro q hq hqlt
        rw [hord _ _ hq hjT'] at hqlt
        have hq' := Finset.mem_Icc.1 hq; rw [hlen] at hq'
        by_cases hqn : q ≤ T.length
        · exact absurd hqlt ((ISA_eq_one_iff T j).1 h1 q (by simp; omega))
        · rw [show q = T.length + 1 by omega]
    · obtain ⟨hp, hlt, hmax⟩ := phi_spec T hjT h1
      have hp' : phi T j ∈ Finset.Icc 1 T'.length := by simp [hlen] at hp ⊢; omega
      rw [PLCP_eq T hjT, if_neg h1, PLCP_eq_of_pred T' hjT' hp' ((hord _ _ hp' hjT').2 hlt)]
      · have hpj : suffix T (phi T j) ≠ suffix T j := ne_of_lt hlt
        rw [LCE_def, LCE_def, hsuf _ (by simp at hp; omega), hsuf _ (by omega), incZ_lcp _ _ hpj]
      · intro q hq hqlt
        rw [hord _ _ hq hjT'] at hqlt
        have hq' := Finset.mem_Icc.1 hq; rw [hlen] at hq'
        have hpT : phi T j ≤ T.length + 1 := by simp at hp; omega
        rw [hsuf q (by omega), hsuf _ hpT]
        rw [le_iff_lt_or_eq, incZ_lt_iff]
        by_cases hqn : q ≤ T.length
        · rcases lt_or_eq_of_le (hmax q (by simp; omega) hqlt) with h | h
          · exact Or.inl h
          · exact Or.inr (by rw [h])
        · rw [show q = T.length + 1 by omega, hlast]
          obtain ⟨a, as, e⟩ := List.exists_cons_of_ne_nil
            (suffix_ne_nil T (j := phi T j) (by simp at hp; omega) (by simp at hp; omega))
          rw [e]; exact Or.inl (List.nil_lt_cons _ _)
  · have hj : T.length + 1 ∈ Finset.Icc 1 T'.length := by simp [hlen]
    apply PLCP_eq_zero_of_ISA_one T' hj
    rw [ISA_eq_one_iff]
    intro p hp hlt
    rw [hord _ _ hp hj, hlast] at hlt
    exact List.not_lt_nil _ hlt

theorem plcpBits_increase (T : List ℕ) :
    plcpBits (increase 1 T ++ [0]) = plcpBits T ++ [false, true] := by
  obtain ⟨h1, h2⟩ := PLCP_increase T
  have h2' : PLCP (increase 1 T ++ [0]) (1 + 1 * T.length) = 0 := by
    rw [show 1 + 1 * T.length = T.length + 1 by ring]; exact h2
  have hlen : (increase 1 T ++ [0]).length = T.length + 1 := by simp [increase]
  unfold plcpBits
  rw [hlen, show 2 * (T.length + 1) = (2 * T.length + 1) + 1 by ring, List.range'_concat,
    List.range'_concat, List.range'_concat, List.map_append, List.map_append, List.append_assoc]
  congr 1
  · apply List.map_congr_left
    intro x hx
    rw [List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false, h2']
    have hx' : x ≤ 2 * T.length := by
      rw [List.mem_range'] at hx; omega
    rw [show (2 * (1 + 1 * T.length) + 0 == x) = false by simp; omega, Bool.or_false]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor <;> rintro ⟨j, hj, e⟩ <;> refine ⟨j, hj, ?_⟩ <;>
      (have hj' := List.mem_range'.1 hj; obtain ⟨i, hi, rfl⟩ := hj') <;>
      [rw [← h1 _ (by omega) (by omega)]; rw [h1 _ (by omega) (by omega)]] <;> exact e
  · simp only [List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, h2']
    have hfalse : ((List.range' 1 T.length).any fun j =>
        2 * j + PLCP (increase 1 T ++ [0]) j == 1 + 1 * (2 * T.length)) = false := by
      rw [List.any_eq_false]
      intro j hj
      rw [List.mem_range'] at hj
      rw [h1 j (by omega) (by omega)]
      have := mark_le T (j := j) (by simp; omega)
      simp; omega
    have hfalse2 : ((List.range' 1 T.length).any fun j =>
        2 * j + PLCP (increase 1 T ++ [0]) j == 1 + 1 * (2 * T.length + 1)) = false := by
      rw [List.any_eq_false]
      intro j hj
      rw [List.mem_range'] at hj
      rw [h1 j (by omega) (by omega)]
      have := mark_le T (j := j) (by simp; omega)
      simp; omega
    rw [hfalse, hfalse2]
    simp
    omega

end Increase
end CentralStrQ


set_option autoImplicit false

namespace CSQ741
open CentralStrQ CentralStrQ.Supplement ConstTimeISA.Main

abbrev f (U : List ℕ) : List ℕ := U.map (· + 1)

theorem L1 : ∀ (U V R R' : List ℕ), U ≠ V → (f U ++ 0 :: R < f V ++ 0 :: R' ↔ U < V)
  | [], [], _, _, h => absurd rfl h
  | [], b :: bs, R, R', _ => by
    simp only [f, List.map_nil, List.nil_append, List.map_cons, List.cons_append]
    exact ⟨fun _ => List.nil_lt_cons _ _, fun _ => List.cons_lt_cons_iff.2 (Or.inl (by omega))⟩
  | a :: as, [], R, R', _ => by
    simp only [f, List.map_nil, List.nil_append, List.map_cons, List.cons_append]
    exact ⟨fun h => by rw [List.cons_lt_cons_iff] at h; omega, fun h => absurd h (List.not_lt_nil _)⟩
  | a :: as, b :: bs, R, R', h => by
    simp only [f, List.map_cons, List.cons_append] at *
    rw [List.cons_lt_cons_iff, List.cons_lt_cons_iff]
    by_cases hab : a = b
    · subst hab
      have ih := L1 as bs R R' (fun e => h (by rw [e]))
      simp only [f] at ih
      rw [ih]; constructor
      · rintro (h | ⟨_, h⟩)
        · exact absurd h (lt_irrefl _)
        · exact Or.inr ⟨rfl, h⟩
      · rintro (h | ⟨_, h⟩)
        · exact absurd h (lt_irrefl _)
        · exact Or.inr ⟨rfl, h⟩
    · constructor
      · rintro (h | ⟨h1, _⟩); · exact Or.inl (by omega)
        omega
      · rintro (h | ⟨h1, _⟩); · exact Or.inl (by omega)
        omega

theorem L2 : ∀ (U V R : List ℕ), f U < f V ++ 0 :: R ↔ U ≤ V
  | [], [], R => by simp [f]
  | [], b :: bs, R => by
    simp only [f, List.map_nil, List.map_cons, List.cons_append]
    exact ⟨fun _ => nil_le' _, fun _ => List.nil_lt_cons _ _⟩
  | a :: as, [], R => by
    simp only [f, List.map_nil, List.nil_append, List.map_cons]
    constructor
    · intro h; rw [List.cons_lt_cons_iff] at h; omega
    · intro h; exact absurd h (not_le.2 (List.nil_lt_cons _ _))
  | a :: as, b :: bs, R => by
    have ih := L2 as bs R
    simp only [f, List.map_cons, List.cons_append] at *
    rw [List.cons_lt_cons_iff, cons_le_cons', ih]
    constructor
    · rintro (h | ⟨h1, h2⟩); · exact Or.inl (by omega)
      exact Or.inr ⟨by omega, h2⟩
    · rintro (h | ⟨rfl, h2⟩); · exact Or.inl (by omega)
      exact Or.inr ⟨rfl, h2⟩

theorem L3 : ∀ (U V R : List ℕ), f U ++ 0 :: R < f V ↔ U < V
  | [], [], R => by simp [f]
  | [], b :: bs, R => by
    simp only [f, List.map_nil, List.nil_append, List.map_cons]
    exact ⟨fun _ => List.nil_lt_cons _ _, fun _ => List.cons_lt_cons_iff.2 (Or.inl (by omega))⟩
  | a :: as, [], R => by
    simp only [f, List.map_nil, List.map_cons, List.cons_append]
    exact ⟨fun h => absurd h (List.not_lt_nil _), fun h => absurd h (List.not_lt_nil _)⟩
  | a :: as, b :: bs, R => by
    have ih := L3 as bs R
    simp only [f, List.map_cons, List.cons_append] at *
    rw [List.cons_lt_cons_iff, List.cons_lt_cons_iff, ih]
    constructor
    · rintro (h | ⟨h1, h2⟩); · exact Or.inl (by omega)
      exact Or.inr ⟨by omega, h2⟩
    · rintro (h | ⟨rfl, h2⟩); · exact Or.inl (by omega)
      exact Or.inr ⟨rfl, h2⟩

theorem L5 (U V : List ℕ) : f U < f V ↔ U < V := by
  have := L3 U V []
  constructor
  · intro h
    rcases lt_trichotomy U V with h' | h' | h'
    · exact h'
    · subst h'; exact absurd h (lt_irrefl _)
    · have h2 := (L2 V U []).2 h'.le

      have h3 : f U < f V := h
      have h4 : ¬ f V < f U := not_lt.2 h3.le

      have h5 := (L2 U V []).1 (lt_trans h3 (by
        rw [show f V ++ [0] = f V ++ 0 :: [] from rfl]
        exact (L2 V V []).2 le_rfl |> fun h => by
          have : f V < f V ++ [0] := by simpa using h
          exact this))
      exact absurd h5 (not_le.2 h')
  · intro h
    rcases lt_trichotomy (f U) (f V) with h' | h' | h'
    · exact h'
    · have : U = V := List.map_injective_iff.2 (fun a b e => by simpa using e) h'
      subst this; exact absurd h (lt_irrefl _)
    · exfalso
      have h5 := (L2 V U []).1 (lt_trans h' (by
        have := (L2 U U []).2 le_rfl; simpa using this))
      exact absurd h (not_lt.2 h5)

theorem L4 (U R : List ℕ) (hU : U ≠ []) : 0 :: R < f U := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hU
  simp only [f, List.map_cons]
  exact List.cons_lt_cons_iff.2 (Or.inl (by omega))

theorem suf_first (T : List ℕ) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ T.length) :
    suffix (increase 1 T ++ [0] ++ increase 1 T) j = f (suffix T j) ++ 0 :: increase 1 T := by
  unfold suffix increase
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega), ← List.map_drop]
  simp [f]

theorem suf_mid (T : List ℕ) :
    suffix (increase 1 T ++ [0] ++ increase 1 T) (T.length + 1) = 0 :: increase 1 T := by
  unfold suffix increase
  rw [List.append_assoc, List.drop_append_of_le_length (by simp)]
  simp

theorem suf_second (T : List ℕ) {y : ℕ} (hy : 1 ≤ y) :
    suffix (increase 1 T ++ [0] ++ increase 1 T) (T.length + 1 + y) = f (suffix T y) := by
  unfold suffix increase
  rw [show T.length + 1 + y - 1 = (List.map (· + 1) T ++ [0]).length + (y - 1) by simp; omega,
    List.drop_append]
  simp [List.map_drop]

theorem card_split (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.Icc 1 (2 * n + 1)).filter p).card =
      ((Finset.Icc 1 n).filter p).card + (if p (n + 1) then 1 else 0) +
        ((Finset.Icc 1 n).filter fun y => p (n + 1 + y)).card := by
  have hU : Finset.Icc 1 (2 * n + 1) = Finset.Icc 1 n ∪
      (insert (n + 1) ((Finset.Icc 1 n).image (n + 1 + ·))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hx
      by_cases h1 : x ≤ n; · exact Or.inl ⟨hx.1, h1⟩
      by_cases h2 : x = n + 1; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨x - (n + 1), ⟨by omega, by omega⟩, by omega⟩)
    · rintro (h | h | ⟨a, ha, rfl⟩) <;> omega
  have hinj : Function.Injective (n + 1 + ·) := fun a b h => by simpa using h
  rw [hU, Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_insert,
    Finset.filter_image]
  · split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ hinj]
      ring
    · rw [Finset.card_image_of_injective _ hinj]; rfl
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image] at hx hx'
    rcases hx'.1 with h | ⟨a, _, rfl⟩ <;> omega

theorem len_T' (T : List ℕ) : (increase 1 T ++ [0] ++ increase 1 T).length = 2 * T.length + 1 := by
  simp [increase]; ring

theorem ISA_first (T : List ℕ) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ T.length) :
    ISA (increase 1 T ++ [0] ++ increase 1 T) j = 2 * ISA T j + 1 := by
  set T' := increase 1 T ++ [0] ++ increase 1 T with hT'
  rw [ISA_eq, len_T', card_split, ISA_eq]
  have hP : suffix T' j = f (suffix T j) ++ 0 :: increase 1 T := suf_first T hj hjn
  have h1 : ((Finset.Icc 1 T.length).filter fun x => suffix T' x < suffix T' j) =
      (Finset.Icc 1 T.length).filter fun x => suffix T x < suffix T j := by
    apply Finset.filter_congr
    intro x hx; simp at hx
    rw [hP, suf_first T hx.1 hx.2]
    by_cases hxj : x = j
    · subst hxj; simp
    · exact L1 _ _ _ _ (fun e => hxj (suffix_inj (by omega) (by omega) (by omega) (by omega) e))
  have h2 : suffix T' (T.length + 1) < suffix T' j := by
    rw [hP, suf_mid]
    obtain ⟨a, as, e⟩ := List.exists_cons_of_ne_nil (suffix_ne_nil T hj hjn)
    rw [e]; simp only [f, List.map_cons, List.cons_append]
    exact List.cons_lt_cons_iff.2 (Or.inl (by omega))
  have h3 : ((Finset.Icc 1 T.length).filter fun y => suffix T' (T.length + 1 + y) < suffix T' j) =
      insert j ((Finset.Icc 1 T.length).filter fun x => suffix T x < suffix T j) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨hy, hlt⟩
      rw [hP, suf_second T hy.1, L2] at hlt
      rcases lt_or_eq_of_le hlt with h | h
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl (suffix_inj (by omega) (by omega) (by omega) (by omega) h)
    · rintro (rfl | ⟨hy, h⟩)
      · refine ⟨⟨hj, hjn⟩, ?_⟩
        rw [hP, suf_second T hj, L2]
      · refine ⟨hy, ?_⟩
        rw [hP, suf_second T hy.1, L2]; exact h.le
  rw [h1, if_pos h2, h3, Finset.card_insert_of_notMem (by simp)]
  ring

theorem ISA_second (T : List ℕ) {y : ℕ} (hy : 1 ≤ y) (hyn : y ≤ T.length) :
    ISA (increase 1 T ++ [0] ++ increase 1 T) (T.length + 1 + y) = 2 * ISA T y := by
  set T' := increase 1 T ++ [0] ++ increase 1 T with hT'
  rw [ISA_eq, len_T', card_split, ISA_eq]
  have hP : suffix T' (T.length + 1 + y) = f (suffix T y) := suf_second T hy
  have h1 : ((Finset.Icc 1 T.length).filter fun x => suffix T' x < suffix T' (T.length + 1 + y)) =
      (Finset.Icc 1 T.length).filter fun x => suffix T x < suffix T y := by
    apply Finset.filter_congr
    intro x hx; simp at hx
    rw [hP, suf_first T hx.1 hx.2, L3]
  have h2 : suffix T' (T.length + 1) < suffix T' (T.length + 1 + y) := by
    rw [hP, suf_mid]; exact L4 _ _ (suffix_ne_nil T hy hyn)
  have h3 : ((Finset.Icc 1 T.length).filter fun x =>
      suffix T' (T.length + 1 + x) < suffix T' (T.length + 1 + y)) =
      (Finset.Icc 1 T.length).filter fun x => suffix T x < suffix T y := by
    apply Finset.filter_congr
    intro x hx; simp at hx
    rw [hP, suf_second T hx.1, L5]
  rw [h1, if_pos h2, h3]
  ring

theorem main (σ n : ℕ) (hσ : 2 ≤ σ) (hn : 2 ≤ n) (hσn : σ ≤ n) (T : List ℕ) (hT : T.length = n)
    (hTs : IsStr σ T) :
    ∀ i : ℕ, 1 ≤ i → i ≤ n →
      (SA T i : ℤ) = n + 1 - LCP (increase 1 T ++ [0] ++ increase 1 T) (2 * i + 1) := by
  intro i hi hin
  subst hT
  set T' := increase 1 T ++ [0] ++ increase 1 T with hT'
  have hiT : i ∈ Finset.Icc 1 T.length := by simp; omega
  set j := SA T i with hjdef
  have hjm := SA_mem T hiT
  have hj : j ∈ Finset.Icc 1 T.length := hjm
  simp only [Finset.mem_Icc] at hj
  have hIj : ISA T j = i := ISA_SA T hiT
  have hm1 : j ∈ Finset.Icc 1 T'.length := by rw [len_T']; simp; omega
  have hm2 : T.length + 1 + j ∈ Finset.Icc 1 T'.length := by rw [len_T']; simp; omega
  have e1 : SA T' (2 * i + 1) = j := by
    rw [← hIj, ← ISA_first T hj.1 hj.2]; exact SA_ISA T' hm1
  have e2 : SA T' (2 * i) = T.length + 1 + j := by
    rw [← hIj, ← ISA_second T hj.1 hj.2]; exact SA_ISA T' hm2
  have hL : LCP T' (2 * i + 1) = T.length + 1 - j := by
    unfold LCP
    rw [if_neg (by omega), show 2 * i + 1 - 1 = 2 * i by omega, e1, e2, LCE_def,
      suf_second T hj.1, suf_first T hj.1 hj.2, (lcp_eq_length_left_iff _ _).2
        (List.prefix_append _ _)]
    simp [suffix_length]; omega
  rw [hL]; push_cast [show j ≤ T.length + 1 by omega]; ring

end CSQ741

open CentralStrQ CentralStrQ.Supplement ConstTimeISA.Main

theorem solution (σ n : ℕ) (hσ : 2 ≤ σ) (hn : 2 ≤ n) (hσn : σ ≤ n) (T : List ℕ) (hT : T.length = n)
    (hTs : IsStr σ T) :
    ∀ i : ℕ, 1 ≤ i → i ≤ n →
      (SA T i : ℤ) = n + 1 - LCP (increase 1 T ++ [0] ++ increase 1 T) (2 * i + 1) :=
  CSQ741.main σ n hσ hn hσn T hT hTs

