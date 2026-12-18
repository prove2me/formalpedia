-- Prove2me | solution 1 for HotellingEq.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:33:24.044834+00:00
-- url     : https://prove2.me/submissions/e4f715ee-b970-479a-b34c-e39148bb543e

import Definitions.hex_fb.hex_cf.Def_HotellingEq_algorithm5
import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

namespace Counted

@[simp] lemma bind_val' {α β : Type} (x : Counted α) (f : α → Counted β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] lemma bind_cost' {α β : Type} (x : Counted α) (f : α → Counted β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] lemma pure_val' {α : Type} (a : α) : (pure a : Counted α).val = a := rfl
@[simp] lemma pure_cost' {α : Type} (a : α) : (pure a : Counted α).cost = 0 := rfl

lemma existsL_val {α : Type} (l : List α) (p : α → Counted Bool) :
    (existsL l p).val = true ↔ ∃ a ∈ l, (p a).val = true := by
  induction l with
  | nil => simp [existsL]
  | cons a l ih => simp [existsL, ih]

lemma findL_val {α : Type} (l : List α) (p : α → Counted Bool) :
    ((findL l p).val = none ↔ ∀ a ∈ l, (p a).val = false) ∧
    (∀ a, (findL l p).val = some a → a ∈ l ∧ (p a).val = true) := by
  induction l with
  | nil => simp [findL]
  | cons a l ih =>
    constructor
    · simp only [findL, bind_val', pure_val', List.mem_cons, forall_eq_or_imp]
      by_cases h : (p a).val = true
      · simp [h]
      · simp [h, ih.1]
    · intro b hb
      simp only [findL, bind_val', pure_val'] at hb
      by_cases h : (p a).val = true
      · simp [h] at hb; subst hb; simp [h]
      · simp [h] at hb; have := ih.2 b hb; simp [this]

end Counted

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma VoterMeasure.measure_congr {R : ℝ} (V : VoterMeasure R) (A B : Set ℝ)
    (h : A ∩ Set.Icc 0 R = B ∩ Set.Icc 0 R) : V.μ A = V.μ B := by
  rw [← measure_inter_conull (s := A) V.concentrated, h, measure_inter_conull V.concentrated]

lemma utilC_val {R : ℝ} (V : VoterMeasure R) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    (utilC (queryF (massOracle V.μ)) R l z r).val = utilTriple V.μ l z r := by
  rcases l with _ | a <;> rcases r with _ | b
  · simp only [utilC, botElim, topElim, Option.elim, bind_val', pure_val', queryF, query, sub,
      Option.getD, utilTriple, lowerBd, upperBd, atomBot, atomTop, massOracle, Fab, massOf]
    have : V.μ (Set.Icc 0 R) = V.μ (region ⊥ ⊤) := V.measure_congr _ _ (by
      ext y; simp [region])
    simp [this]
  · simp only [utilC, botElim, topElim, Option.elim, bind_val', pure_val', queryF, query, sub,
      add, div, Option.getD, utilTriple, lowerBd, upperBd, atomBot, atomTop, massOracle, Fab,
      massOf, mid]
    have : V.μ (Set.Icc 0 ((z + b) / 2)) = V.μ (region ⊥ (((z + b) / 2 : ℝ) : WithTop ℝ)) :=
      V.measure_congr _ _ (by ext y; simp [region]; tauto)
    simp [this]
  · simp only [utilC, botElim, topElim, Option.elim, bind_val', pure_val', queryF, query, sub,
      add, div, Option.getD, utilTriple, lowerBd, upperBd, atomBot, atomTop, massOracle, Fab,
      massOf, mid]
    have : V.μ (Set.Icc ((a + z) / 2) R) = V.μ (region (((a + z) / 2 : ℝ) : WithBot ℝ) ⊤) :=
      V.measure_congr _ _ (by ext y; simp [region]; tauto)
    simp [this]
  · simp only [utilC, botElim, topElim, Option.elim, bind_val', pure_val', queryF, query, sub,
      add, div, Option.getD, utilTriple, lowerBd, upperBd, atomBot, atomTop, massOracle, Fab,
      massOf, mid]
    have : V.μ (Set.Icc ((a + z) / 2) ((z + b) / 2)) =
        V.μ (region (((a + z) / 2 : ℝ) : WithBot ℝ) (((z + b) / 2 : ℝ) : WithTop ℝ)) := by
      congr 1; ext y; simp [region]
    simp [this]

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-! ## Neighbours -/

lemma leftNbr_eq_of (S : Finset ℝ) (t : ℝ) (l : WithBot ℝ)
    (h1 : ∀ b ∈ S, b < t → (b : WithBot ℝ) ≤ l) (h2 : ∀ a : ℝ, l = a → a ∈ S ∧ a < t) :
    leftNbr S t = l := by
  unfold leftNbr
  apply le_antisymm
  · apply Finset.max_le
    intro b hb
    rw [Finset.mem_filter] at hb
    exact h1 b hb.1 hb.2
  · rcases l with _ | a
    · exact bot_le
    · obtain ⟨ha, hat⟩ := h2 a rfl
      exact Finset.le_max (Finset.mem_filter.2 ⟨ha, hat⟩)

lemma rightNbr_eq_of (S : Finset ℝ) (t : ℝ) (r : WithTop ℝ)
    (h1 : ∀ b ∈ S, t < b → r ≤ (b : WithTop ℝ)) (h2 : ∀ a : ℝ, r = a → a ∈ S ∧ t < a) :
    rightNbr S t = r := by
  unfold rightNbr
  apply le_antisymm
  · rcases r with _ | a
    · exact le_top
    · obtain ⟨ha, hat⟩ := h2 a rfl
      exact Finset.min_le (Finset.mem_filter.2 ⟨ha, hat⟩)
  · apply Finset.le_min
    intro b hb
    rw [Finset.mem_filter] at hb
    exact h1 b hb.1 hb.2

lemma leftNbr_le (S : Finset ℝ) (t : ℝ) {b : ℝ} (hb : b ∈ S) (hbt : b < t) :
    (b : WithBot ℝ) ≤ leftNbr S t :=
  Finset.le_max (Finset.mem_filter.2 ⟨hb, hbt⟩)

lemma rightNbr_le (S : Finset ℝ) (t : ℝ) {b : ℝ} (hb : b ∈ S) (hbt : t < b) :
    rightNbr S t ≤ (b : WithTop ℝ) :=
  Finset.min_le (Finset.mem_filter.2 ⟨hb, hbt⟩)

lemma leftNbr_mem {S : Finset ℝ} {t a : ℝ} (h : leftNbr S t = (a : WithBot ℝ)) : a ∈ S ∧ a < t := by
  have := Finset.mem_of_max h
  exact Finset.mem_filter.1 this

lemma rightNbr_mem {S : Finset ℝ} {t a : ℝ} (h : rightNbr S t = (a : WithTop ℝ)) : a ∈ S ∧ t < a := by
  have := Finset.mem_of_min h
  exact Finset.mem_filter.1 this

lemma leftNbr_lt (S : Finset ℝ) (t : ℝ) : leftNbr S t < (t : WithBot ℝ) := by
  rcases h : leftNbr S t with _ | a
  · exact WithBot.bot_lt_coe t
  · exact WithBot.coe_lt_coe.2 (leftNbr_mem h).2

lemma lt_rightNbr (S : Finset ℝ) (t : ℝ) : (t : WithTop ℝ) < rightNbr S t := by
  rcases h : rightNbr S t with _ | a
  · exact WithTop.coe_lt_top t
  · exact WithTop.coe_lt_coe.2 (rightNbr_mem h).2

lemma leftNbr_mono {A B : Finset ℝ} (h : A ⊆ B) (t : ℝ) : leftNbr A t ≤ leftNbr B t :=
  Finset.max_mono (Finset.filter_subset_filter _ h)

lemma rightNbr_anti {A B : Finset ℝ} (h : A ⊆ B) (t : ℝ) : rightNbr B t ≤ rightNbr A t :=
  Finset.min_mono (Finset.filter_subset_filter _ h)

@[simp] lemma botSet_bot : botSet (⊥ : WithBot ℝ) = ∅ := rfl
@[simp] lemma botSet_coe (a : ℝ) : botSet (a : WithBot ℝ) = {a} := rfl

lemma mem_botSet {l : WithBot ℝ} {x : ℝ} : x ∈ botSet l ↔ l = (x : WithBot ℝ) := by
  cases l using WithBot.recBotCoe with
  | bot => simp
  | coe a => simp [eq_comm]

lemma leftNbr_insert_self (A : Finset ℝ) (z : ℝ) : leftNbr (insert z A) z = leftNbr A z := by
  unfold leftNbr; congr 1; ext x; simp; intro h; rintro rfl; exact (lt_irrefl _ h).elim

lemma rightNbr_insert_self (A : Finset ℝ) (z : ℝ) : rightNbr (insert z A) z = rightNbr A z := by
  unfold rightNbr; congr 1; ext x; simp; intro h; rintro rfl; exact (lt_irrefl _ h).elim

lemma utilSet_insert_self (μ : Measure ℝ) (A : Finset ℝ) (z : ℝ) :
    utilSet μ (insert z A) z = utilTriple μ (leftNbr A z) z (rightNbr A z) := by
  simp [utilSet, leftNbr_insert_self, rightNbr_insert_self]

/-- Adding a point below another point that is already below `t` does not change the left
neighbour of `t`. -/
lemma leftNbr_union_botSet (A : Finset ℝ) (l : WithBot ℝ) {s t : ℝ} (hs : s ∈ A) (hst : s < t)
    (hl : l < (s : WithBot ℝ)) : leftNbr (A ∪ botSet l) t = leftNbr A t := by
  cases l using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    have has : a < s := WithBot.coe_lt_coe.1 hl
    unfold leftNbr
    apply le_antisymm
    · apply Finset.max_le
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_union, botSet_coe, Finset.mem_singleton] at hb
      rcases hb with ⟨hb | rfl, hbt⟩
      · exact Finset.le_max (Finset.mem_filter.2 ⟨hb, hbt⟩)
      · exact le_trans (WithBot.coe_le_coe.2 has.le) (Finset.le_max (Finset.mem_filter.2 ⟨hs, hst⟩))
    · exact Finset.max_mono (Finset.filter_subset_filter _ Finset.subset_union_left)

lemma rightNbr_union_botSet (A : Finset ℝ) (l : WithBot ℝ) {t : ℝ} (hl : l ≤ (t : WithBot ℝ)) :
    rightNbr (A ∪ botSet l) t = rightNbr A t := by
  unfold rightNbr
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, mem_botSet]
  constructor
  · rintro ⟨hx | hx, htx⟩
    · exact ⟨hx, htx⟩
    · subst hx; exact absurd (WithBot.coe_le_coe.1 hl) (not_le.2 htx)
  · rintro ⟨hx, htx⟩; exact ⟨Or.inl hx, htx⟩

/-! ## Utilities -/

lemma VoterMeasure.real_le {R : ℝ} (V : VoterMeasure R) {A B : Set ℝ} (h : A ⊆ B) :
    massOf V.μ A ≤ massOf V.μ B := by
  have := V.isFinite
  exact measureReal_mono h

lemma mem_region {a : WithBot ℝ} {b : WithTop ℝ} {y : ℝ} :
    y ∈ region a b ↔ a ≤ (y : WithBot ℝ) ∧ (y : WithTop ℝ) ≤ b := Iff.rfl

lemma massOf_union_singleton {R : ℝ} (V : VoterMeasure R) (A : Set ℝ) (x : ℝ) (hx : x ∉ A) :
    massOf V.μ (A ∪ {x}) = massOf V.μ A + massOf V.μ {x} := by
  have := V.isFinite
  unfold massOf
  exact measureReal_union (Set.disjoint_singleton_right.2 hx) (measurableSet_singleton x)

lemma atomTop_nonneg (μ : Measure ℝ) (b : WithTop ℝ) : 0 ≤ atomTop μ b := by
  cases b using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe b => exact ENNReal.toReal_nonneg

lemma atomBot_nonneg (μ : Measure ℝ) (b : WithBot ℝ) : 0 ≤ atomBot μ b := by
  cases b using WithBot.recBotCoe with
  | bot => exact le_rfl
  | coe b => exact ENNReal.toReal_nonneg

lemma lowerBd_lt {l : WithBot ℝ} {z : ℝ} (hl : l < (z : WithBot ℝ)) :
    lowerBd l z < (z : WithBot ℝ) := by
  cases l using WithBot.recBotCoe with
  | bot => exact WithBot.bot_lt_coe z
  | coe a =>
    have : a < z := WithBot.coe_lt_coe.1 hl
    show ((mid a z : ℝ) : WithBot ℝ) < z
    exact WithBot.coe_lt_coe.2 (by unfold mid; linarith)

lemma lt_upperBd {r : WithTop ℝ} {z : ℝ} (hr : (z : WithTop ℝ) < r) :
    (z : WithTop ℝ) < upperBd z r := by
  cases r using WithTop.recTopCoe with
  | top => exact WithTop.coe_lt_top z
  | coe b =>
    have : z < b := WithTop.coe_lt_coe.1 hr
    show (z : WithTop ℝ) < ((mid z b : ℝ) : WithTop ℝ)
    exact WithTop.coe_lt_coe.2 (by unfold mid; linarith)

lemma utilTriple_mono_right {R : ℝ} (V : VoterMeasure R) {l : WithBot ℝ} {z : ℝ}
    (hl : l < (z : WithBot ℝ)) {r r' : WithTop ℝ} (hr : (z : WithTop ℝ) < r) (hrr : r ≤ r') :
    utilTriple V.μ l z r ≤ utilTriple V.μ l z r' := by
  unfold utilTriple
  cases r' using WithTop.recTopCoe with
  | top =>
    have h1 : region (lowerBd l z) (upperBd z r) ⊆ region (lowerBd l z) (upperBd z ⊤) := by
      intro y hy; exact ⟨hy.1, le_top⟩
    have h2 := V.real_le h1
    have h3 := atomTop_nonneg V.μ (upperBd z r)
    have h4 : atomTop V.μ (upperBd z ⊤) = 0 := rfl
    linarith
  | coe b' =>
    cases r using WithTop.recTopCoe with
    | top => exact absurd hrr (by simp)
    | coe b =>
      have hbb : b ≤ b' := WithTop.coe_le_coe.1 hrr
      have hzb : z < b := WithTop.coe_lt_coe.1 hr
      rcases hbb.eq_or_lt with h | h
      · subst h; exact le_rfl
      · have hm : mid z b < mid z b' := by unfold mid; linarith
        have hlo := lowerBd_lt hl
        set lo := lowerBd l z
        have e1 : upperBd z (b : WithTop ℝ) = ((mid z b : ℝ) : WithTop ℝ) := rfl
        have e2 : upperBd z (b' : WithTop ℝ) = ((mid z b' : ℝ) : WithTop ℝ) := rfl
        rw [e1, e2]
        have hnot : mid z b' ∉ region lo ((mid z b : ℝ) : WithTop ℝ) := by
          intro hy; exact absurd (WithTop.coe_le_coe.1 hy.2) (not_le.2 hm)
        have hsub : region lo ((mid z b : ℝ) : WithTop ℝ) ∪ {mid z b'} ⊆
            region lo ((mid z b' : ℝ) : WithTop ℝ) := by
          intro y hy
          rcases hy with hy | hy
          · exact ⟨hy.1, le_trans hy.2 (WithTop.coe_le_coe.2 hm.le)⟩
          · rw [Set.mem_singleton_iff] at hy; subst hy
            refine ⟨?_, le_rfl⟩
            have : z < mid z b' := by unfold mid; linarith
            exact le_trans hlo.le (WithBot.coe_le_coe.2 this.le)
        have h1 := V.real_le hsub
        rw [massOf_union_singleton V _ _ hnot] at h1
        have h3 : 0 ≤ atomTop V.μ ((mid z b : ℝ) : WithTop ℝ) := atomTop_nonneg _ _
        have h4 : atomTop V.μ ((mid z b' : ℝ) : WithTop ℝ) = massOf V.μ {mid z b'} := rfl
        rw [h4]
        have h5 : 0 ≤ massOf V.μ {mid z b'} := ENNReal.toReal_nonneg
        linarith

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma utilTriple_mono_left {R : ℝ} (V : VoterMeasure R) {r : WithTop ℝ} {z : ℝ}
    (hr : (z : WithTop ℝ) < r) {l l' : WithBot ℝ} (hl : l < (z : WithBot ℝ)) (hll : l' ≤ l) :
    utilTriple V.μ l z r ≤ utilTriple V.μ l' z r := by
  unfold utilTriple
  cases l' using WithBot.recBotCoe with
  | bot =>
    have h1 : region (lowerBd l z) (upperBd z r) ⊆ region (lowerBd ⊥ z) (upperBd z r) := by
      intro y hy; exact ⟨bot_le, hy.2⟩
    have h2 := V.real_le h1
    have h3 := atomBot_nonneg V.μ (lowerBd l z)
    have h4 : atomBot V.μ (lowerBd ⊥ z) = 0 := rfl
    linarith
  | coe a' =>
    cases l using WithBot.recBotCoe with
    | bot => exact absurd hll (by simp)
    | coe a =>
      have haa : a' ≤ a := WithBot.coe_le_coe.1 hll
      have haz : a < z := WithBot.coe_lt_coe.1 hl
      rcases haa.eq_or_lt with h | h
      · subst h; exact le_rfl
      · have hm : mid a' z < mid a z := by unfold mid; linarith
        have hhi := lt_upperBd hr
        set hi := upperBd z r
        have e1 : lowerBd (a : WithBot ℝ) z = ((mid a z : ℝ) : WithBot ℝ) := rfl
        have e2 : lowerBd (a' : WithBot ℝ) z = ((mid a' z : ℝ) : WithBot ℝ) := rfl
        rw [e1, e2]
        have hnot : mid a' z ∉ region ((mid a z : ℝ) : WithBot ℝ) hi := by
          intro hy; exact absurd (WithBot.coe_le_coe.1 hy.1) (not_le.2 hm)
        have hsub : region ((mid a z : ℝ) : WithBot ℝ) hi ∪ {mid a' z} ⊆
            region ((mid a' z : ℝ) : WithBot ℝ) hi := by
          intro y hy
          rcases hy with hy | hy
          · exact ⟨le_trans (WithBot.coe_le_coe.2 hm.le) hy.1, hy.2⟩
          · rw [Set.mem_singleton_iff] at hy; subst hy
            refine ⟨le_rfl, ?_⟩
            have : mid a' z < z := by unfold mid; linarith
            exact le_trans (WithTop.coe_le_coe.2 this.le) hhi.le
        have h1 := V.real_le hsub
        rw [massOf_union_singleton V _ _ hnot] at h1
        have h3 : 0 ≤ atomBot V.μ ((mid a z : ℝ) : WithBot ℝ) := atomBot_nonneg _ _
        have h4 : atomBot V.μ ((mid a' z : ℝ) : WithBot ℝ) = massOf V.μ {mid a' z} := rfl
        rw [h4]
        have h5 : 0 ≤ massOf V.μ {mid a' z} := ENNReal.toReal_nonneg
        linarith

lemma utilTriple_mono {R : ℝ} (V : VoterMeasure R) {l l' : WithBot ℝ} {z : ℝ}
    {r r' : WithTop ℝ} (hl : l < (z : WithBot ℝ)) (hr : (z : WithTop ℝ) < r) (hll : l' ≤ l)
    (hrr : r ≤ r') : utilTriple V.μ l z r ≤ utilTriple V.μ l' z r' :=
  le_trans (utilTriple_mono_right V hl hr hrr)
    (utilTriple_mono_left V (lt_of_lt_of_le hr hrr) hl hll)

lemma region_formula_nonneg {R : ℝ} (V : VoterMeasure R) (lo : WithBot ℝ) (hi : WithTop ℝ) (z : ℝ)
    (hlo : lo < (z : WithBot ℝ)) (hhi : (z : WithTop ℝ) < hi) :
    0 ≤ massOf V.μ (region lo hi) - atomBot V.μ lo / 2 - atomTop V.μ hi / 2 := by
  cases lo using WithBot.recBotCoe with
  | bot =>
    cases hi using WithTop.recTopCoe with
    | top =>
      have : atomBot V.μ ⊥ = 0 := rfl
      have : atomTop V.μ ⊤ = 0 := rfl
      have : 0 ≤ massOf V.μ (region ⊥ ⊤) := ENNReal.toReal_nonneg
      linarith
    | coe b =>
      have : atomBot V.μ ⊥ = 0 := rfl
      have e : atomTop V.μ (b : WithTop ℝ) = massOf V.μ {b} := rfl
      have hsub : {b} ⊆ region ⊥ (b : WithTop ℝ) := by
        intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨bot_le, le_rfl⟩
      have := V.real_le hsub
      have : 0 ≤ massOf V.μ {b} := ENNReal.toReal_nonneg
      linarith
  | coe a =>
    cases hi using WithTop.recTopCoe with
    | top =>
      have : atomTop V.μ ⊤ = 0 := rfl
      have e : atomBot V.μ (a : WithBot ℝ) = massOf V.μ {a} := rfl
      have hsub : {a} ⊆ region (a : WithBot ℝ) ⊤ := by
        intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨le_rfl, le_top⟩
      have := V.real_le hsub
      have : 0 ≤ massOf V.μ {a} := ENNReal.toReal_nonneg
      linarith
    | coe b =>
      have hab : a < b := by
        have h1 := WithBot.coe_lt_coe.1 hlo
        have h2 := WithTop.coe_lt_coe.1 hhi
        linarith
      have e1 : atomBot V.μ (a : WithBot ℝ) = massOf V.μ {a} := rfl
      have e2 : atomTop V.μ (b : WithTop ℝ) = massOf V.μ {b} := rfl
      have hsub : {a} ∪ {b} ⊆ region (a : WithBot ℝ) (b : WithTop ℝ) := by
        intro y hy
        rcases hy with hy | hy <;> rw [Set.mem_singleton_iff] at hy <;> subst hy
        · exact ⟨le_rfl, WithTop.coe_le_coe.2 hab.le⟩
        · exact ⟨WithBot.coe_le_coe.2 hab.le, le_rfl⟩
      have := V.real_le hsub
      rw [massOf_union_singleton V _ _ (by simp [hab.ne'])] at this
      have : 0 ≤ massOf V.μ {a} := ENNReal.toReal_nonneg
      have : 0 ≤ massOf V.μ {b} := ENNReal.toReal_nonneg
      linarith

lemma utilTriple_nonneg {R : ℝ} (V : VoterMeasure R) {l : WithBot ℝ} {z : ℝ} {r : WithTop ℝ}
    (hl : l < (z : WithBot ℝ)) (hr : (z : WithTop ℝ) < r) : 0 ≤ utilTriple V.μ l z r :=
  region_formula_nonneg V _ _ z (lowerBd_lt hl) (lt_upperBd hr)

lemma utilSet_nonneg {R : ℝ} (V : VoterMeasure R) (S : Finset ℝ) (s : ℝ) :
    0 ≤ utilSet V.μ S s :=
  utilTriple_nonneg V (leftNbr_lt S s) (lt_rightNbr S s)

/-- Removing candidates never lowers the utility of a newcomer at `z`. -/
lemma utilSet_insert_anti {R : ℝ} (V : VoterMeasure R) {A B : Finset ℝ} (h : A ⊆ B) (z : ℝ) :
    utilSet V.μ (insert z B) z ≤ utilSet V.μ (insert z A) z := by
  rw [utilSet_insert_self, utilSet_insert_self]
  exact utilTriple_mono V (leftNbr_lt B z) (lt_rightNbr B z) (leftNbr_mono h z)
    (rightNbr_anti h z)

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-- The semantic layers of the table. -/
def Lsem (D : DPSpec) : ℕ → Layer
  | 0 => fun l s r mu md => (baseCell D l s r mu md).val
  | t + 1 => fun l s r mu md => (stepCell D (decide (t = 0)) (Lsem D t) l s r mu md).val

lemma tables_val (D : DPSpec) (m : ℕ) : ∀ t, ∀ t' ≤ t, (tables D m t).val t' = Lsem D t'
  | 0, t', h => by
    have : t' = 0 := by omega
    subst this
    rfl
  | t + 1, t', h => by
    have ih := tables_val D m t
    show (if t' = t + 1 then _ else _) = _
    split_ifs with h'
    · subst h'
      funext l s r mu md
      show (stepCell D (decide (t = 0)) ((tables D m t).val t) l s r mu md).val = _
      rw [ih t le_rfl]
      rfl
    · exact ih t' (by omega)

lemma table_eq (D : DPSpec) (m i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m) :
    table D m i = Lsem D (m - i) :=
  tables_val D m (m - 1) (m - i) (by omega)

lemma baseCell_val (D : DPSpec) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) :
    (baseCell D l s r mu md).val = true ↔ (D.cell l s r mu md).val = true ∧ r = ⊤ := by
  simp [baseCell, charge]

lemma stepCell_val (D : DPSpec) (last : Bool) (nxt : Layer) (l : WithBot ℝ) (s : ℝ)
    (r : WithTop ℝ) (mu md : ℝ) :
    (stepCell D last nxt l s r mu md).val = true ↔ (D.cell l s r mu md).val = true ∧
      ∃ r' : ℝ, r = (r' : WithTop ℝ) ∧ ∃ t ∈ nextDom D last, ∃ mu' ∈ D.vals, ∃ md' ∈ D.vals,
        (r' : WithTop ℝ) < t ∧ D.link mu md mu' md' = true ∧ nxt (s : WithBot ℝ) r' t mu' md' = true := by
  cases r using WithTop.recTopCoe with
  | top =>
    simp only [stepCell, bind_val', pure_val', Bool.and_eq_true]
    have : (topElim (⊤ : WithTop ℝ) (pure false : Counted Bool) (fun r' =>
          existsL (nextDom D last) fun t =>
            existsL D.vals fun mu' =>
              existsL D.vals fun md' => do
                let g ← ltTop r' t
                charge 3
                let v ← lookupLayer nxt (↑s) r' t mu' md'
                pure (g && D.link mu md mu' md' && v))).val = false := rfl
    simp [this]
  | coe r' =>
    simp only [stepCell, bind_val', pure_val', Bool.and_eq_true]
    simp only [topElim, Option.elim]
    rw [existsL_val]
    simp only [existsL_val, bind_val', pure_val', ltTop, lookupLayer, charge, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h1, t, ht, mu', hmu', md', hmd', ⟨hg, hl⟩, hv⟩
      exact ⟨h1, r', rfl, t, ht, mu', hmu', md', hmd', hg, hl, hv⟩
    · rintro ⟨h1, r'', hr, t, ht, mu', hmu', md', hmd', hg, hl, hv⟩
      have : r' = r'' := WithTop.coe_injective hr
      subst this
      exact ⟨h1, t, ht, mu', hmu', md', hmd', ⟨hg, hl⟩, hv⟩

lemma Lsem_zero (D : DPSpec) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) :
    Lsem D 0 l s r mu md = true ↔ (D.cell l s r mu md).val = true ∧ r = ⊤ :=
  baseCell_val D l s r mu md

lemma Lsem_succ (D : DPSpec) (t : ℕ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) :
    Lsem D (t + 1) l s r mu md = true ↔ (D.cell l s r mu md).val = true ∧
      ∃ r' : ℝ, r = (r' : WithTop ℝ) ∧ ∃ u ∈ nextDom D (decide (t = 0)), ∃ mu' ∈ D.vals,
        ∃ md' ∈ D.vals, (r' : WithTop ℝ) < u ∧ D.link mu md mu' md' = true ∧
          Lsem D t (s : WithBot ℝ) r' u mu' md' = true :=
  stepCell_val D _ _ l s r mu md

lemma mem_nextDom (D : DPSpec) (last : Bool) (u : WithTop ℝ) :
    u ∈ nextDom D last ↔ (last = true ∧ u = ⊤) ∨ (last = false ∧ ∃ a ∈ D.pos, u = (a : WithTop ℝ)) := by
  cases last <;> simp [nextDom, eq_comm]

lemma finalTest_val (D : DPSpec) (m : ℕ) (hm : 1 ≤ m) :
    (finalTest D m).val = true ↔ ∃ s1 ∈ D.pos, ∃ s2 ∈ rightDom D.pos, ∃ mu ∈ D.vals, ∃ md ∈ D.vals,
      Lsem D (m - 1) ⊥ s1 s2 mu md = true := by
  simp only [finalTest, bind_val', existsL_val, lookupLayer]
  rw [tables_val D m (m - 1) (m - 1) le_rfl]
  simp only [startDom, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, ⟨s1, h1, s2, h2, mu, h3, md, h4, rfl⟩, hv⟩
    exact ⟨s1, h1, s2, h2, mu, h3, md, h4, hv⟩
  · rintro ⟨s1, h1, s2, h2, mu, h3, md, h4, hv⟩
    exact ⟨_, ⟨s1, h1, s2, h2, mu, h3, md, h4, rfl⟩, hv⟩

lemma mapL_val {α β : Type} (l : List α) (f : α → Counted β) :
    (mapL l f).val = l.map (fun a => (f a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapL, ih]

lemma maxL_val {α : Type} (init : ℝ) (l : List α) (f : α → Counted ℝ) (v : ℝ) :
    (maxL init l f).val ≤ v ↔ init ≤ v ∧ ∀ a ∈ l, (f a).val ≤ v := by
  induction l with
  | nil => simp [maxL]
  | cons a l ih =>
    simp only [maxL, bind_val', pure_val', le, List.mem_cons, forall_eq_or_imp]
    by_cases h : (f a).val ≤ (maxL init l f).val
    · simp only [h, decide_true, ite_true]
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, le_trans h (ih.2 ⟨h1, h2⟩), h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · simp only [h, decide_false]
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro hv
        have : (maxL init l f).val ≤ v := le_trans (le_of_lt (not_le.1 h)) hv
        rw [ih] at this
        exact ⟨this.1, hv, this.2⟩
      · rintro ⟨_, h2, _⟩; exact h2

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma mem_leftDom (P : List ℝ) (l : WithBot ℝ) :
    l ∈ leftDom P ↔ ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ P := by
  cases l using WithBot.recBotCoe with
  | bot => simp [leftDom]
  | coe a => simp [leftDom]

lemma mem_rightDom (P : List ℝ) (r : WithTop ℝ) :
    r ∈ rightDom P ↔ ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P := by
  cases r using WithTop.recTopCoe with
  | top => simp [rightDom]
  | coe a => simp [rightDom]

lemma mem_sortedPc (Pc : Finset ℕ) (x : ℝ) : x ∈ sortedPc Pc ↔ x ∈ PcR Pc := by
  simp [sortedPc, PcR]

lemma bestUC_le (P : List ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ)
    (p : WithBot ℝ) (q : WithTop ℝ) (v : ℝ) :
    (bestUC P util p q).val ≤ v ↔ 0 ≤ v ∧ ∀ z ∈ P, p < (z : WithBot ℝ) → (z : WithTop ℝ) < q →
      (util p z q).val ≤ v := by
  unfold bestUC
  rw [maxL_val]
  have key : ∀ z, (do
      let a ← ltBot p z
      let b ← ltTop z q
      if a && b then util p z q else pure 0 : Counted ℝ).val =
      if p < (z : WithBot ℝ) ∧ (z : WithTop ℝ) < q then (util p z q).val else 0 := by
    intro z
    simp only [bind_val', ltBot, ltTop]
    by_cases h1 : p < (z : WithBot ℝ) <;> by_cases h2 : (z : WithTop ℝ) < q <;> simp [h1, h2]
  simp only [key]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun z hz h1 h2 => ?_⟩
    have := h z hz
    rwa [if_pos ⟨h1, h2⟩] at this
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun z hz => ?_⟩
    split_ifs with hh
    · exact h z hz hh.1 hh.2
    · exact h0

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma min_eq_coe_iff (T : Finset ℝ) (s : ℝ) : T.min = (s : WithTop ℝ) ↔ s ∈ T ∧ ∀ b ∈ T, s ≤ b := by
  constructor
  · intro h
    exact ⟨Finset.mem_of_min h, fun b hb => Finset.min_le_of_eq hb h⟩
  · rintro ⟨hs, h⟩
    exact le_antisymm (Finset.min_le hs) (Finset.le_min fun b hb => WithTop.coe_le_coe.2 (h b hb))

lemma rightNbr_coe_iff (T : Finset ℝ) (s a : ℝ) :
    rightNbr T s = (a : WithTop ℝ) ↔ a ∈ T ∧ s < a ∧ ∀ b ∈ T, s < b → a ≤ b := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := rightNbr_mem h
    exact ⟨h1, h2, fun b hb hsb => WithTop.coe_le_coe.1 (h ▸ rightNbr_le T s hb hsb)⟩
  · rintro ⟨h1, h2, h3⟩
    apply rightNbr_eq_of
    · intro b hb hsb; exact WithTop.coe_le_coe.2 (h3 b hb hsb)
    · intro a' ha'; cases WithTop.coe_injective ha'; exact ⟨h1, h2⟩

lemma rightNbr_top_iff (T : Finset ℝ) (s : ℝ) : rightNbr T s = ⊤ ↔ ∀ b ∈ T, b ≤ s := by
  constructor
  · intro h b hb
    by_contra hc
    have := rightNbr_le T s hb (not_le.1 hc)
    rw [h] at this
    exact absurd this (by simp)
  · intro h
    apply rightNbr_eq_of
    · intro b hb hsb; exact absurd (h b hb) (not_le.2 hsb)
    · intro a ha; exact absurd ha (by simp)

/-- (L1) -/
lemma leftNbr_min (T : Finset ℝ) (l : WithBot ℝ) (s : ℝ) (hT : T.min = (s : WithTop ℝ))
    (hl : l < (s : WithBot ℝ)) : leftNbr (T ∪ botSet l) s = l := by
  rw [min_eq_coe_iff] at hT
  apply leftNbr_eq_of
  · intro b hb hbs
    rcases Finset.mem_union.1 hb with hb | hb
    · exact absurd (hT.2 b hb) (not_le.2 hbs)
    · exact le_of_eq (mem_botSet.1 hb).symm
  · intro a ha
    subst ha
    exact ⟨Finset.mem_union_right _ (mem_botSet.2 rfl), WithBot.coe_lt_coe.1 hl⟩

/-- (L3) a point between `l` and the minimum `s`. -/
lemma nbrs_below_min (T : Finset ℝ) (l : WithBot ℝ) (s z : ℝ) (hT : T.min = (s : WithTop ℝ))
    (hlz : l < (z : WithBot ℝ)) (hzs : z < s) :
    leftNbr (T ∪ botSet l) z = l ∧ rightNbr (T ∪ botSet l) z = (s : WithTop ℝ) := by
  rw [min_eq_coe_iff] at hT
  constructor
  · apply leftNbr_eq_of
    · intro b hb hbz
      rcases Finset.mem_union.1 hb with hb | hb
      · exact absurd (hT.2 b hb) (not_le.2 (hbz.trans hzs))
      · exact le_of_eq (mem_botSet.1 hb).symm
    · intro a ha
      subst ha
      exact ⟨Finset.mem_union_right _ (mem_botSet.2 rfl), WithBot.coe_lt_coe.1 hlz⟩
  · rw [rightNbr_union_botSet _ _ hlz.le, rightNbr_coe_iff]
    exact ⟨hT.1, hzs, fun b hb _ => hT.2 b hb⟩

/-- (L4) a point between the minimum `s` and its right neighbour `r'`. -/
lemma nbrs_above_min (T : Finset ℝ) (l : WithBot ℝ) (s z : ℝ) (r : WithTop ℝ)
    (hT : T.min = (s : WithTop ℝ)) (hr : rightNbr T s = r) (hl : l < (s : WithBot ℝ))
    (hsz : s < z) (hzr : (z : WithTop ℝ) < r) :
    leftNbr (T ∪ botSet l) z = (s : WithBot ℝ) ∧ rightNbr (T ∪ botSet l) z = r := by
  rw [min_eq_coe_iff] at hT
  constructor
  · rw [leftNbr_union_botSet _ _ hT.1 hsz hl]
    apply leftNbr_eq_of
    · intro b hb hbz
      apply WithBot.coe_le_coe.2
      by_contra hc
      have h1 := rightNbr_le T s hb (not_le.1 hc)
      rw [hr] at h1
      exact absurd (lt_of_lt_of_le hzr h1) (not_lt.2 (WithTop.coe_le_coe.2 hbz.le))
    · intro a ha; cases WithBot.coe_injective ha; exact ⟨hT.1, hsz⟩
  · rw [rightNbr_union_botSet _ _ (le_trans hl.le (WithBot.coe_le_coe.2 hsz.le))]
    rw [← hr]
    apply rightNbr_eq_of
    · intro b hb hzb
      exact rightNbr_le T s hb (hsz.trans hzb)
    · intro a ha
      obtain ⟨h1, h2⟩ := rightNbr_mem ha
      refine ⟨h1, ?_⟩
      rw [ha] at hr; rw [← hr] at hzr
      exact WithTop.coe_lt_coe.1 hzr

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma union_botSet_coe (A : Finset ℝ) (s : ℝ) : A ∪ botSet (s : WithBot ℝ) = insert s A := by
  ext x; simp [or_comm]

lemma nbrs_union_botSet (A : Finset ℝ) (l : WithBot ℝ) {s t : ℝ} (hs : s ∈ A) (hst : s < t)
    (hl : l < (s : WithBot ℝ)) :
    leftNbr (A ∪ botSet l) t = leftNbr A t ∧ rightNbr (A ∪ botSet l) t = rightNbr A t :=
  ⟨leftNbr_union_botSet A l hs hst hl,
    rightNbr_union_botSet A l (le_trans hl.le (WithBot.coe_le_coe.2 hst.le))⟩

lemma utilSet_union_botSet (μ : Measure ℝ) (A : Finset ℝ) (l : WithBot ℝ) {s t : ℝ} (hs : s ∈ A)
    (hst : s < t) (hl : l < (s : WithBot ℝ)) : utilSet μ (A ∪ botSet l) t = utilSet μ A t := by
  obtain ⟨h1, h2⟩ := nbrs_union_botSet A l hs hst hl
  simp [utilSet, h1, h2]

lemma utilSet_insert_union_botSet (μ : Measure ℝ) (A : Finset ℝ) (l : WithBot ℝ) {s z : ℝ}
    (hs : s ∈ A) (hsz : s < z) (hl : l < (s : WithBot ℝ)) :
    utilSet μ (insert z (A ∪ botSet l)) z = utilSet μ (insert z A) z := by
  obtain ⟨h1, h2⟩ := nbrs_union_botSet A l hs hsz hl
  rw [utilSet_insert_self, utilSet_insert_self, h1, h2]

/-- The right-hand side of Lemmas 3/4 (with `k = m − i`). -/
def RHSPred (μ : Measure ℝ) (Q P : Set ℝ) (ε : ℝ) (k : ℕ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (mu md : ℝ) : Prop :=
  md - ε ≤ mu ∧ ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ P ∧ T.card = k + 1 ∧ T.min = (s : WithTop ℝ) ∧
    rightNbr T s = r ∧
    (∀ t ∈ T, BestUBound μ Q (leftNbr (T ∪ botSet l) t) (rightNbr (T ∪ botSet l) t)
      (utilSet μ (T ∪ botSet l) t + ε)) ∧
    (∀ t ∈ T, mu ≤ utilSet μ (T ∪ botSet l) t) ∧
    (∀ z ∈ Q, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l → utilSet μ (insert z (T ∪ botSet l)) z ≤ md)

lemma c_below (μ : Measure ℝ) (Q : Set ℝ) (T : Finset ℝ) (l : WithBot ℝ) (s md : ℝ)
    (hT : T.min = (s : WithTop ℝ))
    (hc : ∀ z ∈ Q, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l → utilSet μ (insert z (T ∪ botSet l)) z ≤ md) :
    BestUBound μ Q l (s : WithTop ℝ) md := by
  intro z hz ⟨hlz, hzs⟩
  have hzs' : z < s := WithTop.coe_lt_coe.1 hzs
  obtain ⟨h1, h2⟩ := nbrs_below_min T l s z hT hlz hzs'
  have hmin := (min_eq_coe_iff T s).1 hT
  have hnot : z ∉ T ∪ botSet l := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact absurd (hmin.2 z h) (not_le.2 hzs')
    · rw [mem_botSet] at h; rw [h] at hlz; exact lt_irrefl _ hlz
  have := hc z hz hlz.le hnot
  rwa [utilSet_insert_self, h1, h2] at this

lemma c_above (μ : Measure ℝ) (Q : Set ℝ) (T : Finset ℝ) (l : WithBot ℝ) (s md : ℝ)
    (r : WithTop ℝ) (hT : T.min = (s : WithTop ℝ)) (hr : rightNbr T s = r) (hl : l < (s : WithBot ℝ))
    (hc : ∀ z ∈ Q, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l → utilSet μ (insert z (T ∪ botSet l)) z ≤ md) :
    BestUBound μ Q (s : WithBot ℝ) r md := by
  intro z hz ⟨hsz, hzr⟩
  have hsz' : s < z := WithBot.coe_lt_coe.1 hsz
  obtain ⟨h1, h2⟩ := nbrs_above_min T l s z r hT hr hl hsz' hzr
  have hnot : z ∉ T ∪ botSet l := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · have := rightNbr_le T s h hsz'
      rw [hr] at this
      exact absurd (lt_of_lt_of_le hzr this) (lt_irrefl _)
    · rw [mem_botSet] at h; rw [h] at hl
      exact absurd (hl.trans hsz) (lt_irrefl _)
  have := hc z hz (le_trans hl.le hsz.le) hnot
  rwa [utilSet_insert_self, h1, h2] at this

lemma nbrs_min (T : Finset ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (hT : T.min = (s : WithTop ℝ)) (hr : rightNbr T s = r) (hl : l < (s : WithBot ℝ)) :
    leftNbr (T ∪ botSet l) s = l ∧ rightNbr (T ∪ botSet l) s = r :=
  ⟨leftNbr_min T l s hT hl, by rw [rightNbr_union_botSet _ _ hl.le, hr]⟩

lemma utilSet_min (μ : Measure ℝ) (T : Finset ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (hT : T.min = (s : WithTop ℝ)) (hr : rightNbr T s = r) (hl : l < (s : WithBot ℝ)) :
    utilSet μ (T ∪ botSet l) s = utilTriple μ l s r := by
  obtain ⟨h1, h2⟩ := nbrs_min T l s r hT hr hl
  simp [utilSet, h1, h2]

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-- The semantics of a cell with conditions C1′ (slack `ε`). -/
def CellSem (μ : Measure ℝ) (Q : Set ℝ) (ε : ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) :
    Prop :=
  l < (s : WithBot ℝ) ∧ (s : WithTop ℝ) < r ∧ md - ε ≤ mu ∧
    BestUBound μ Q l r (utilTriple μ l s r + ε) ∧ mu ≤ utilTriple μ l s r ∧
    BestUBound μ Q l (s : WithTop ℝ) md ∧ BestUBound μ Q (s : WithBot ℝ) r md

theorem core_Lsem {R : ℝ} (V : VoterMeasure R) (D : DPSpec) (P Q : Set ℝ) (ε : ℝ)
    (hpos : ∀ x, x ∈ D.pos ↔ x ∈ P)
    (hvals : ∀ x ∈ D.vals, 0 ≤ x)
    (hcell : ∀ l s r mu md, 0 ≤ md →
      ((D.cell l s r mu md).val = true ↔ CellSem V.μ Q ε l s r mu md))
    (hlink : ∀ mu md mu' md', D.link mu md mu' md' = true ↔ (mu ≤ mu' ∧ md - ε ≤ mu ∧ md' ≤ md)) :
    ∀ k (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ), s ∈ P →
      (∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P) → l < (s : WithBot ℝ) → mu ∈ D.vals → md ∈ D.vals →
      (Lsem D k l s r mu md = true ↔ RHSPred V.μ Q P ε k l s r mu md) := by
  intro k
  induction k with
  | zero =>
    intro l s r mu md hs hrP hls hmu hmd
    rw [Lsem_zero, hcell _ _ _ _ _ (hvals md hmd)]
    constructor
    · rintro ⟨⟨-, hsr, h1, hbu, hmuu, hbl, hbr⟩, rfl⟩
      have hT : ({s} : Finset ℝ).min = (s : WithTop ℝ) := Finset.min_singleton
      have hr : rightNbr {s} s = ⊤ := (rightNbr_top_iff _ _).2 (by simp)
      refine ⟨h1, {s}, by simpa using hs, by simp, hT, hr, ?_, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_singleton] at ht; subst ht
        obtain ⟨e1, e2⟩ := nbrs_min {t} l t ⊤ hT hr hls
        rw [e1, e2, utilSet_min V.μ {t} l t ⊤ hT hr hls]
        exact hbu
      · intro t ht
        rw [Finset.mem_singleton] at ht; subst ht
        rw [utilSet_min V.μ {t} l t ⊤ hT hr hls]; exact hmuu
      · intro z hz hlz hzn
        have hzs : z ≠ s := fun h => hzn (Finset.mem_union_left _ (by simp [h]))
        have hlz' : l < (z : WithBot ℝ) := lt_of_le_of_ne hlz (fun h => hzn
          (Finset.mem_union_right _ (mem_botSet.2 h)))
        rcases lt_or_gt_of_ne hzs with h | h
        · obtain ⟨e1, e2⟩ := nbrs_below_min {s} l s z hT hlz' h
          rw [utilSet_insert_self, e1, e2]
          exact hbl z hz ⟨hlz', WithTop.coe_lt_coe.2 h⟩
        · obtain ⟨e1, e2⟩ := nbrs_above_min {s} l s z ⊤ hT hr hls h (WithTop.coe_lt_top z)
          rw [utilSet_insert_self, e1, e2]
          exact hbr z hz ⟨WithBot.coe_lt_coe.2 h, WithTop.coe_lt_top z⟩
    · rintro ⟨h1, T, hTP, hcard, hT, hr, ha, hb, hc⟩
      have hmin := (min_eq_coe_iff T s).1 hT
      have hTs : T = {s} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
        rw [ha] at hmin ⊢
        simp at hmin; rw [hmin.1]
      subst hTs
      have hrt : r = ⊤ := by rw [← hr]; exact (rightNbr_top_iff _ _).2 (by simp)
      subst hrt
      obtain ⟨e1, e2⟩ := nbrs_min {s} l s ⊤ hT hr hls
      have hu := utilSet_min V.μ {s} l s ⊤ hT hr hls
      refine ⟨⟨hls, WithTop.coe_lt_top s, h1, ?_, ?_, c_below V.μ Q {s} l s md hT hc,
        c_above V.μ Q {s} l s md ⊤ hT hr hls hc⟩, rfl⟩
      · have := ha s (by simp); rwa [e1, e2, hu] at this
      · have := hb s (by simp); rwa [hu] at this
  | succ t ih =>
    intro l s r mu md hs hrP hls hmu hmd
    rw [Lsem_succ, hcell _ _ _ _ _ (hvals md hmd)]
    constructor
    · rintro ⟨⟨-, hsr, h1, hbu, hmuu, hbl, hbr⟩, r', rfl, u, hu, mu', hmu', md', hmd', hru, hl, hnext⟩
      rw [hlink] at hl
      obtain ⟨hl1, -, hl3⟩ := hl
      have hsr' : s < r' := WithTop.coe_lt_coe.1 hsr
      have huP : ∀ a : ℝ, u = (a : WithTop ℝ) → a ∈ P := by
        intro a ha
        rcases (mem_nextDom D _ u).1 hu with ⟨-, hu'⟩ | ⟨-, b, hb, hb'⟩
        · rw [hu'] at ha; exact absurd ha (by simp)
        · rw [hb'] at ha; have := WithTop.coe_injective ha; subst this; exact (hpos _).1 hb
      obtain ⟨h1', T', hT'P, hcard', hT', hr', ha', hb', hc'⟩ :=
        (ih (s : WithBot ℝ) r' u mu' md' (hrP r' rfl) huP (WithBot.coe_lt_coe.2 hsr') hmu' hmd').1 hnext
      have hmin' := (min_eq_coe_iff T' r').1 hT'
      have hsT' : ∀ b ∈ T', s < b := fun b hb => lt_of_lt_of_le hsr' (hmin'.2 b hb)
      have hsnot : s ∉ T' := fun h => lt_irrefl _ (hsT' s h)
      set T := insert s T' with hTdef
      have hTeq : T' ∪ botSet (s : WithBot ℝ) = T := union_botSet_coe T' s
      have hT : T.min = (s : WithTop ℝ) := by
        rw [min_eq_coe_iff]
        refine ⟨Finset.mem_insert_self _ _, ?_⟩
        intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact le_rfl
        · exact (hsT' b hb).le
      have hr : rightNbr T s = (r' : WithTop ℝ) := by
        rw [rightNbr_coe_iff]
        refine ⟨Finset.mem_insert_of_mem hmin'.1, hsr', ?_⟩
        intro b hb hsb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd hsb (lt_irrefl _)
        · exact hmin'.2 b hb
      have hsT : s ∈ T := Finset.mem_insert_self _ _
      refine ⟨h1, T, ?_, ?_, hT, hr, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hs
        · exact hT'P hx
      · rw [Finset.card_insert_of_notMem hsnot, hcard']
      · intro t0 ht0
        rcases Finset.mem_insert.1 ht0 with rfl | ht0
        · obtain ⟨e1, e2⟩ := nbrs_min T l t0 _ hT hr hls
          rw [e1, e2, utilSet_min V.μ T l t0 _ hT hr hls]
          exact hbu
        · obtain ⟨e1, e2⟩ := nbrs_union_botSet T l hsT (hsT' t0 ht0) hls
          rw [e1, e2, utilSet_union_botSet V.μ T l hsT (hsT' t0 ht0) hls, ← hTeq]
          exact ha' t0 ht0
      · intro t0 ht0
        rcases Finset.mem_insert.1 ht0 with rfl | ht0
        · rw [utilSet_min V.μ T l t0 _ hT hr hls]; exact hmuu
        · rw [utilSet_union_botSet V.μ T l hsT (hsT' t0 ht0) hls, ← hTeq]
          exact le_trans hl1 (hb' t0 ht0)
      · intro z hz hlz hzn
        have hzs : z ≠ s := fun h => hzn (Finset.mem_union_left _ (by rw [h]; exact hsT))
        have hlz' : l < (z : WithBot ℝ) := lt_of_le_of_ne hlz (fun h => hzn
          (Finset.mem_union_right _ (mem_botSet.2 h)))
        rcases lt_or_gt_of_ne hzs with h | h
        · obtain ⟨e1, e2⟩ := nbrs_below_min T l s z hT hlz' h
          rw [utilSet_insert_self, e1, e2]
          exact hbl z hz ⟨hlz', WithTop.coe_lt_coe.2 h⟩
        · rw [utilSet_insert_union_botSet V.μ T l hsT h hls, ← hTeq]
          have hzn' : z ∉ T' ∪ botSet (s : WithBot ℝ) := by
            rw [hTeq]; exact fun hh => hzn (Finset.mem_union_left _ hh)
          exact le_trans (hc' z hz (WithBot.coe_le_coe.2 h.le) hzn') hl3
    · rintro ⟨h1, T, hTP, hcard, hT, hr, ha, hb, hc⟩
      have hmin := (min_eq_coe_iff T s).1 hT
      -- `r` is finite
      obtain ⟨b0, hb0T, hb0s⟩ : ∃ b ∈ T, b ≠ s := by
        by_contra hcon
        push Not at hcon
        have : T ⊆ {s} := fun x hx => by rw [Finset.mem_singleton]; exact hcon x hx
        have := Finset.card_le_card this
        rw [hcard] at this; simp at this
      have hsb0 : s < b0 := lt_of_le_of_ne (hmin.2 b0 hb0T) (Ne.symm hb0s)
      obtain ⟨r', rfl⟩ : ∃ r' : ℝ, r = (r' : WithTop ℝ) := by
        cases r using WithTop.recTopCoe with
        | top => exact absurd ((rightNbr_top_iff T s).1 hr b0 hb0T) (not_le.2 hsb0)
        | coe a => exact ⟨a, rfl⟩
      obtain ⟨hr'T, hsr', hr'min⟩ := (rightNbr_coe_iff T s r').1 hr
      set T' := T.erase s with hT'def
      have hTeq : T' ∪ botSet (s : WithBot ℝ) = T := by
        rw [union_botSet_coe]; exact Finset.insert_erase hmin.1
      have hT' : T'.min = (r' : WithTop ℝ) := by
        rw [min_eq_coe_iff]
        refine ⟨Finset.mem_erase.2 ⟨(ne_of_lt hsr').symm, hr'T⟩, ?_⟩
        intro b hb
        obtain ⟨hbs, hbT⟩ := Finset.mem_erase.1 hb
        exact hr'min b hbT (lt_of_le_of_ne (hmin.2 b hbT) (Ne.symm hbs))
      have hcard' : T'.card = t + 1 := by
        rw [Finset.card_erase_of_mem hmin.1, hcard]; rfl
      have hsT' : ∀ b ∈ T', s < b := fun b hb =>
        lt_of_lt_of_le hsr' (Finset.min_le_of_eq hb hT')
      set u := rightNbr T' r' with hu
      have huP : ∀ a : ℝ, u = (a : WithTop ℝ) → a ∈ P := by
        intro a ha
        exact hTP (Finset.mem_of_mem_erase (rightNbr_mem ha).1)
      have hudom : u ∈ nextDom D (decide (t = 0)) := by
        rw [mem_nextDom]
        by_cases ht : t = 0
        · left
          refine ⟨by simp [ht], ?_⟩
          rw [hu, rightNbr_top_iff]
          intro b hb
          subst ht
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard'
          have hr'm := Finset.mem_of_min hT'
          rw [ha] at hb hr'm
          rw [Finset.mem_singleton] at hb hr'm
          rw [hb, hr'm]
        · right
          refine ⟨by simp [ht], ?_⟩
          obtain ⟨b1, hb1T, hb1r⟩ : ∃ b ∈ T', b ≠ r' := by
            by_contra hcon
            push Not at hcon
            have : T' ⊆ {r'} := fun x hx => by rw [Finset.mem_singleton]; exact hcon x hx
            have := Finset.card_le_card this
            rw [hcard'] at this; simp at this; exact ht this
          have hrb1 : r' < b1 := lt_of_le_of_ne (Finset.min_le_of_eq hb1T hT') (Ne.symm hb1r)
          cases hu' : u using WithTop.recTopCoe with
          | top =>
            rw [hu, rightNbr_top_iff] at hu'
            exact absurd (hu' b1 hb1T) (not_le.2 hrb1)
          | coe a => exact ⟨a, (hpos a).2 (huP a hu'), rfl⟩
      have hRHS' : RHSPred V.μ Q P ε t (s : WithBot ℝ) r' u mu md := by
        refine ⟨h1, T', fun x hx => hTP (Finset.mem_of_mem_erase hx), hcard', hT', rfl, ?_, ?_, ?_⟩
        · intro t0 ht0
          rw [hTeq]
          have := ha t0 (Finset.mem_of_mem_erase ht0)
          rwa [utilSet_union_botSet V.μ T l hmin.1 (hsT' t0 ht0) hls,
            (nbrs_union_botSet T l hmin.1 (hsT' t0 ht0) hls).1,
            (nbrs_union_botSet T l hmin.1 (hsT' t0 ht0) hls).2] at this
        · intro t0 ht0
          rw [hTeq]
          have := hb t0 (Finset.mem_of_mem_erase ht0)
          rwa [utilSet_union_botSet V.μ T l hmin.1 (hsT' t0 ht0) hls] at this
        · intro z hz hsz hzn
          rw [hTeq] at hzn ⊢
          have hsz' : s < z := by
            rcases (WithBot.coe_le_coe.1 hsz).lt_or_eq with h | h
            · exact h
            · subst h; exact absurd hmin.1 hzn
          have := hc z hz (le_trans hls.le hsz) (by
            intro hh
            rcases Finset.mem_union.1 hh with hh | hh
            · exact hzn hh
            · rw [mem_botSet] at hh; rw [hh] at hls
              exact absurd (hls.trans (WithBot.coe_lt_coe.2 hsz')) (lt_irrefl _))
          rwa [utilSet_insert_union_botSet V.μ T l hmin.1 hsz' hls] at this
      have hnext := (ih (s : WithBot ℝ) r' u mu md (hTP hr'T) huP (WithBot.coe_lt_coe.2 hsr')
        hmu hmd).2 hRHS'
      obtain ⟨e1, e2⟩ := nbrs_min T l s _ hT hr hls
      have hus := utilSet_min V.μ T l s _ hT hr hls
      refine ⟨⟨hls, WithTop.coe_lt_coe.2 hsr', h1, ?_, ?_, c_below V.μ Q T l s md hT hc,
        c_above V.μ Q T l s md _ hT hr hls hc⟩, r', rfl, u, hudom, mu, hmu, md, hmd,
        lt_rightNbr T' r', ?_, hnext⟩
      · have := ha s hmin.1; rwa [e1, e2, hus] at this
      · have := hb s hmin.1; rwa [hus] at this
      · rw [hlink]; exact ⟨le_rfl, h1, le_rfl⟩

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-- A possibly-dummy right candidate as a finite set. -/
def topSet' (r : WithTop ℝ) : Finset ℝ := topElim r ∅ (fun a => {a})

lemma mem_topSet' {r : WithTop ℝ} {x : ℝ} : x ∈ topSet' r ↔ r = (x : WithTop ℝ) := by
  cases r using WithTop.recTopCoe with
  | top => show x ∈ (∅ : Finset ℝ) ↔ _; simp
  | coe a => show x ∈ ({a} : Finset ℝ) ↔ _; simp [eq_comm]

lemma tripleVal_mem_Vset (μ : Measure ℝ) (P : Set ℝ) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ)
    (hl : ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ P) (hz : z ∈ P) (hr : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P)
    (hlz : l < (z : WithBot ℝ)) (hzr : (z : WithTop ℝ) < r) : utilTriple μ l z r ∈ Vset μ P := by
  refine ⟨insert z (botSet l ∪ topSet' r), ?_, z, Finset.mem_insert_self _ _, ?_⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
      Finset.mem_coe, mem_botSet, mem_topSet'] at hx
    rcases hx with rfl | hx | hx
    · exact hz
    · exact hl x hx
    · exact hr x hx
  · rw [utilSet_insert_self]
    have e1 : leftNbr (botSet l ∪ topSet' r) z = l := by
      apply leftNbr_eq_of
      · intro b hb hbz
        rcases Finset.mem_union.1 hb with hb | hb
        · exact le_of_eq (mem_botSet.1 hb).symm
        · rw [mem_topSet'] at hb; rw [hb] at hzr
          exact absurd (WithTop.coe_lt_coe.1 hzr) (not_lt.2 hbz.le)
      · intro a ha; subst ha
        exact ⟨Finset.mem_union_left _ (mem_botSet.2 rfl), WithBot.coe_lt_coe.1 hlz⟩
    have e2 : rightNbr (botSet l ∪ topSet' r) z = r := by
      apply rightNbr_eq_of
      · intro b hb hzb
        rcases Finset.mem_union.1 hb with hb | hb
        · rw [mem_botSet] at hb; rw [hb] at hlz
          exact absurd (WithBot.coe_lt_coe.1 hlz) (not_lt.2 hzb.le)
        · exact le_of_eq (mem_topSet'.1 hb)
      · intro a ha; subst ha
        exact ⟨Finset.mem_union_right _ (mem_topSet'.2 rfl), WithTop.coe_lt_coe.1 hzr⟩
    rw [e1, e2]

lemma Vset_iff (μ : Measure ℝ) (P : Set ℝ) (x : ℝ) : x ∈ Vset μ P ↔
    ∃ l : WithBot ℝ, ∃ z : ℝ, ∃ r : WithTop ℝ, (∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ P) ∧ z ∈ P ∧
      (∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P) ∧ l < (z : WithBot ℝ) ∧ (z : WithTop ℝ) < r ∧
      x = utilTriple μ l z r := by
  constructor
  · rintro ⟨S, hS, s, hs, rfl⟩
    refine ⟨leftNbr S s, s, rightNbr S s, ?_, hS hs, ?_, leftNbr_lt S s, lt_rightNbr S s, rfl⟩
    · intro a ha; exact hS (leftNbr_mem ha).1
    · intro a ha; exact hS (rightNbr_mem ha).1
  · rintro ⟨l, z, r, hl, hz, hr, hlz, hzr, rfl⟩
    exact tripleVal_mem_Vset μ P l z r hl hz hr hlz hzr

lemma mem_tripleDom (P : List ℝ) (c : WithBot ℝ × ℝ × WithTop ℝ) :
    c ∈ tripleDom P ↔ c.1 ∈ leftDom P ∧ c.2.1 ∈ P ∧ c.2.2 ∈ rightDom P := by
  obtain ⟨l, z, r⟩ := c
  simp [tripleDom]

lemma mem_valsC (P : List ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ) (x : ℝ) :
    x ∈ (valsC P util).val ↔ ∃ l : WithBot ℝ, ∃ z : ℝ, ∃ r : WithTop ℝ, l ∈ leftDom P ∧ z ∈ P ∧
      r ∈ rightDom P ∧ l < (z : WithBot ℝ) ∧ (z : WithTop ℝ) < r ∧ x = (util l z r).val := by
  simp only [valsC, bind_val', pure_val', mapL_val, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨L, ⟨⟨l, z, r⟩, hc, rfl⟩, hx⟩
    rw [mem_tripleDom] at hc
    simp only [bind_val', ltBot, ltTop] at hx
    by_cases h1 : l < (z : WithBot ℝ) <;> by_cases h2 : (z : WithTop ℝ) < r <;>
      simp [h1, h2] at hx
    exact ⟨l, z, r, hc.1, hc.2.1, hc.2.2, h1, h2, hx⟩
  · rintro ⟨l, z, r, h1, h2, h3, h4, h5, rfl⟩
    refine ⟨_, ⟨(l, z, r), (mem_tripleDom P _).2 ⟨h1, h2, h3⟩, rfl⟩, ?_⟩
    simp [ltBot, ltTop, h4, h5]

/-! ## Section 2 instantiation -/

lemma mem_vals5 {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (x : ℝ) :
    x ∈ (vals5 Pc R (massOracle V.μ)).val ↔ x ∈ Vset V.μ (↑(PcR Pc) : Set ℝ) := by
  rw [vals5, mem_valsC, Vset_iff]
  simp only [utilC_val, mem_leftDom, mem_rightDom, mem_sortedPc, Finset.mem_coe]

lemma vals5_nonneg {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) :
    ∀ x ∈ (vals5 Pc R (massOracle V.μ)).val, 0 ≤ x := by
  intro x hx
  rw [mem_vals5, Vset_iff] at hx
  obtain ⟨l, z, r, -, -, -, hlz, hzr, rfl⟩ := hx
  exact utilTriple_nonneg V hlz hzr

lemma bestUC5_le {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (p : WithBot ℝ) (q : WithTop ℝ)
    (v : ℝ) (hv : 0 ≤ v) :
    (bestUC (sortedPc Pc) (utilC (queryF (massOracle V.μ)) R) p q).val ≤ v ↔
      BestUBound V.μ (↑(PcR Pc) : Set ℝ) p q v := by
  rw [bestUC_le]
  simp only [utilC_val, mem_sortedPc, hv, true_and]
  constructor
  · intro h z hz ⟨h1, h2⟩; exact h z hz h1 h2
  · intro h z hz h1 h2; exact h z hz ⟨h1, h2⟩

lemma cellC1'_val (ε : ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ)
    (bestU : WithBot ℝ → WithTop ℝ → Counted ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (mu md : ℝ) :
    (cellC1' ε util bestU l s r mu md).val = true ↔ l < (s : WithBot ℝ) ∧ (s : WithTop ℝ) < r ∧
      md - ε ≤ mu ∧ (bestU l r).val - ε ≤ (util l s r).val ∧ mu ≤ (util l s r).val ∧
      (bestU l (s : WithTop ℝ)).val ≤ md ∧ (bestU (s : WithBot ℝ) r).val ≤ md := by
  simp [cellC1', ltBot, ltTop, le, sub, and_assoc]

lemma cellC1_val (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ)
    (bestU : WithBot ℝ → WithTop ℝ → Counted ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (mu md : ℝ) :
    (cellC1 util bestU l s r mu md).val = true ↔ l < (s : WithBot ℝ) ∧ (s : WithTop ℝ) < r ∧
      md ≤ mu ∧ (bestU l r).val ≤ (util l s r).val ∧ mu ≤ (util l s r).val ∧
      (bestU l (s : WithTop ℝ)).val ≤ md ∧ (bestU (s : WithBot ℝ) r).val ≤ md := by
  simp [cellC1, ltBot, ltTop, le, and_assoc]

lemma spec5Eps_cell {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (W : List ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) (hmd : 0 ≤ md) :
    ((spec5Eps Pc R (massOracle V.μ) ε W).cell l s r mu md).val = true ↔
      CellSem V.μ (↑(PcR Pc) : Set ℝ) ε l s r mu md := by
  simp only [spec5Eps]
  rw [cellC1'_val, utilC_val]
  unfold CellSem
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hu := utilTriple_nonneg V h1 h2
    refine ⟨h1, h2, h3, ?_, h5, (bestUC5_le V Pc _ _ md hmd).1 h6, (bestUC5_le V Pc _ _ md hmd).1 h7⟩
    exact (bestUC5_le V Pc _ _ _ (by linarith)).1 (by linarith)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hu := utilTriple_nonneg V h1 h2
    refine ⟨h1, h2, h3, ?_, h5, (bestUC5_le V Pc _ _ md hmd).2 h6, (bestUC5_le V Pc _ _ md hmd).2 h7⟩
    have := (bestUC5_le V Pc l r _ (by linarith)).2 h4
    linarith

lemma spec5_cell {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ)
    (W : List ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) (hmd : 0 ≤ md) :
    ((spec5 Pc R (massOracle V.μ) W).cell l s r mu md).val = true ↔
      CellSem V.μ (↑(PcR Pc) : Set ℝ) 0 l s r mu md := by
  simp only [spec5]
  rw [cellC1_val, utilC_val]
  unfold CellSem
  simp only [sub_zero, add_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hu := utilTriple_nonneg V h1 h2
    exact ⟨h1, h2, h3, (bestUC5_le V Pc _ _ _ hu).1 h4, h5, (bestUC5_le V Pc _ _ md hmd).1 h6,
      (bestUC5_le V Pc _ _ md hmd).1 h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hu := utilTriple_nonneg V h1 h2
    exact ⟨h1, h2, h3, (bestUC5_le V Pc _ _ _ hu).2 h4, h5, (bestUC5_le V Pc _ _ md hmd).2 h6,
      (bestUC5_le V Pc _ _ md hmd).2 h7⟩

lemma linkC2'_iff (ε mu md mu' md' : ℝ) :
    linkC2' ε mu md mu' md' = true ↔ (mu ≤ mu' ∧ md - ε ≤ mu ∧ md' ≤ md) := by
  simp [linkC2']

lemma linkC2_iff (mu md mu' md' : ℝ) :
    linkC2 mu md mu' md' = true ↔ (mu ≤ mu' ∧ md - 0 ≤ mu ∧ md' ≤ md) := by
  simp [linkC2]

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

theorem lemma_4_core {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (ε : ℝ) (hε : 0 ≤ ε) (m i : ℕ) (hi : 1 ≤ i)
    (him : i ≤ m) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ)
    (hs : s ∈ PcR Pc)
    (hrP : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ PcR Pc) (hls : l < (s : WithBot ℝ))
    (hmu : mu ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) (hmd : md ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) :
    table5Eps Pc R (massOracle V.μ) ε m i l s r mu md = true ↔
      RHSPred V.μ (↑(PcR Pc) : Set ℝ) (↑(PcR Pc) : Set ℝ) ε (m - i) l s r mu md := by
  unfold table5Eps
  rw [table_eq _ m i hi him]
  apply core_Lsem V _ _ _ ε
  · intro x; simp [spec5Eps, mem_sortedPc]
  · exact vals5_nonneg V Pc
  · intro l s r mu md hmd; exact spec5Eps_cell V Pc ε hε _ l s r mu md hmd
  · intro mu md mu' md'; exact linkC2'_iff ε mu md mu' md'
  · exact hs
  · exact hrP
  · exact hls
  · exact (mem_vals5 V Pc mu).2 hmu
  · exact (mem_vals5 V Pc md).2 hmd

theorem lemma_3_core {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m i : ℕ) (hi : 1 ≤ i)
    (him : i ≤ m) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ)
    (hs : s ∈ PcR Pc)
    (hrP : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ PcR Pc) (hls : l < (s : WithBot ℝ))
    (hmu : mu ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) (hmd : md ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) :
    table5 Pc R (massOracle V.μ) m i l s r mu md = true ↔
      RHSPred V.μ (↑(PcR Pc) : Set ℝ) (↑(PcR Pc) : Set ℝ) 0 (m - i) l s r mu md := by
  unfold table5
  rw [table_eq _ m i hi him]
  apply core_Lsem V _ _ _ 0
  · intro x; simp [spec5, mem_sortedPc]
  · exact vals5_nonneg V Pc
  · intro l s r mu md hmd; exact spec5_cell V Pc _ l s r mu md hmd
  · intro mu md mu' md'; exact linkC2_iff mu md mu' md'
  · exact hs
  · exact hrP
  · exact hls
  · exact (mem_vals5 V Pc mu).2 hmu
  · exact (mem_vals5 V Pc md).2 hmd

/-- Lemma 4 as stated on the platform. -/
theorem lemma_4' {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (ε : ℝ) (hε : 0 ≤ ε) (m i : ℕ) (hi : 1 ≤ i)
    (him : i ≤ m) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) (hl : l = ⊥ ↔ i = 1)
    (hlP : ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ PcR Pc) (hs : s ∈ PcR Pc) (hr : r = ⊤ ↔ i = m)
    (hrP : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ PcR Pc) (hls : l < (s : WithBot ℝ))
    (hsr : (s : WithTop ℝ) < r) (hmu : mu ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) (hmd : md ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) :
    table5Eps Pc R (massOracle V.μ) ε m i l s r mu md = true ↔
      (md - ε ≤ mu ∧ ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ (↑(PcR Pc) : Set ℝ) ∧ T.card = m - i + 1 ∧
        T.min = (s : WithTop ℝ) ∧ rightNbr T s = r ∧
        (∀ t ∈ T, BestUBound V.μ (↑(PcR Pc) : Set ℝ) (leftNbr (T ∪ botSet l) t) (rightNbr (T ∪ botSet l) t)
          (utilSet V.μ (T ∪ botSet l) t + ε)) ∧
        (∀ t ∈ T, mu ≤ utilSet V.μ (T ∪ botSet l) t) ∧
        (∀ z ∈ PcR Pc, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l →
          utilSet V.μ (insert z (T ∪ botSet l)) z ≤ md)) := by
  rw [lemma_4_core V Pc ε hε m i hi him l s r mu md hs hrP hls hmu hmd]
  rfl

theorem lemma_3' {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m i : ℕ) (hi : 1 ≤ i)
    (him : i ≤ m) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) (hl : l = ⊥ ↔ i = 1)
    (hlP : ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ PcR Pc) (hs : s ∈ PcR Pc) (hr : r = ⊤ ↔ i = m)
    (hrP : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ PcR Pc) (hls : l < (s : WithBot ℝ))
    (hsr : (s : WithTop ℝ) < r) (hmu : mu ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) (hmd : md ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) :
    table5 Pc R (massOracle V.μ) m i l s r mu md = true ↔
      (md ≤ mu ∧ ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ (↑(PcR Pc) : Set ℝ) ∧ T.card = m - i + 1 ∧
        T.min = (s : WithTop ℝ) ∧ rightNbr T s = r ∧
        (∀ t ∈ T, BestUBound V.μ (↑(PcR Pc) : Set ℝ) (leftNbr (T ∪ botSet l) t) (rightNbr (T ∪ botSet l) t)
          (utilSet V.μ (T ∪ botSet l) t)) ∧
        (∀ t ∈ T, mu ≤ utilSet V.μ (T ∪ botSet l) t) ∧
        (∀ z ∈ PcR Pc, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l →
          utilSet V.μ (insert z (T ∪ botSet l)) z ≤ md)) := by
  rw [lemma_3_core V Pc m i hi him l s r mu md hs hrP hls hmu hmd]
  unfold RHSPred
  simp only [sub_zero, add_zero, Finset.mem_coe]

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma nbrs_erase_between (S : Finset ℝ) {x z : ℝ} (hx : x ∈ S)
    (h1 : leftNbr S x < (z : WithBot ℝ)) (h2 : (z : WithTop ℝ) < rightNbr S x) :
    leftNbr (S.erase x) z = leftNbr S x ∧ rightNbr (S.erase x) z = rightNbr S x := by
  constructor
  · apply leftNbr_eq_of
    · intro b hb hbz
      obtain ⟨hbx, hbS⟩ := Finset.mem_erase.1 hb
      rcases lt_or_gt_of_ne hbx with h | h
      · exact leftNbr_le S x hbS h
      · have := lt_of_lt_of_le h2 (rightNbr_le S x hbS h)
        exact absurd (WithTop.coe_lt_coe.1 this) (not_lt.2 hbz.le)
    · intro a ha
      obtain ⟨haS, hax⟩ := leftNbr_mem ha
      rw [ha] at h1
      exact ⟨Finset.mem_erase.2 ⟨hax.ne, haS⟩, WithBot.coe_lt_coe.1 h1⟩
  · apply rightNbr_eq_of
    · intro b hb hzb
      obtain ⟨hbx, hbS⟩ := Finset.mem_erase.1 hb
      rcases lt_or_gt_of_ne hbx with h | h
      · have := lt_of_le_of_lt (leftNbr_le S x hbS h) h1
        exact absurd (WithBot.coe_lt_coe.1 this) (not_lt.2 hzb.le)
      · exact rightNbr_le S x hbS h
    · intro a ha
      obtain ⟨haS, hxa⟩ := rightNbr_mem ha
      rw [ha] at h2
      exact ⟨Finset.mem_erase.2 ⟨hxa.ne', haS⟩, WithTop.coe_lt_coe.1 h2⟩

lemma leftNbr_erase_of_not_lt (S : Finset ℝ) {x z : ℝ} (h : ¬ x < z) :
    leftNbr (S.erase x) z = leftNbr S z := by
  unfold leftNbr; congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, hb⟩, hbz⟩; exact ⟨hb, hbz⟩
  · rintro ⟨hb, hbz⟩; exact ⟨⟨fun e => h (e ▸ hbz), hb⟩, hbz⟩

lemma rightNbr_erase_of_not_lt (S : Finset ℝ) {x z : ℝ} (h : ¬ z < x) :
    rightNbr (S.erase x) z = rightNbr S z := by
  unfold rightNbr; congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, hb⟩, hbz⟩; exact ⟨hb, hbz⟩
  · rintro ⟨hb, hbz⟩; exact ⟨⟨fun e => h (e ▸ hbz), hb⟩, hbz⟩

lemma utilSet_erase_outside (μ : Measure ℝ) (S : Finset ℝ) {x z : ℝ} (hx : x ∈ S) (hz : z ∉ S)
    (h : ¬ (leftNbr S x < (z : WithBot ℝ) ∧ (z : WithTop ℝ) < rightNbr S x)) :
    utilSet μ (insert z (S.erase x)) z = utilSet μ (insert z S) z := by
  rw [utilSet_insert_self, utilSet_insert_self]
  have hzx : z ≠ x := fun e => hz (e ▸ hx)
  rcases lt_or_gt_of_ne hzx with hlt | hgt
  · -- z < x: the left neighbour of x is a point `a ∈ S` with `z < a`
    have hzR : (z : WithTop ℝ) < rightNbr S x :=
      lt_trans (WithTop.coe_lt_coe.2 hlt) (lt_rightNbr S x)
    have hL : ¬ leftNbr S x < (z : WithBot ℝ) := fun h' => h ⟨h', hzR⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, leftNbr S x = (a : WithBot ℝ) := by
      cases hh : leftNbr S x using WithBot.recBotCoe with
      | bot => rw [hh] at hL; exact absurd (WithBot.bot_lt_coe z) hL
      | coe a => exact ⟨a, rfl⟩
    obtain ⟨haS, hax⟩ := leftNbr_mem ha
    rw [ha] at hL
    have hza : z < a := lt_of_le_of_ne (WithBot.coe_le_coe.1 (not_lt.1 hL)) (fun e => hz (e ▸ haS))
    rw [leftNbr_erase_of_not_lt S (not_lt.2 hlt.le)]
    congr 1
    apply rightNbr_eq_of
    · intro b hb hzb; exact rightNbr_le S z (Finset.mem_of_mem_erase hb) hzb
    · intro c hc
      obtain ⟨hcS, hzc⟩ := rightNbr_mem hc
      have hca : c ≤ a := WithTop.coe_le_coe.1 (hc ▸ rightNbr_le S z haS hza)
      exact ⟨Finset.mem_erase.2 ⟨(lt_of_le_of_lt hca hax).ne, hcS⟩, hzc⟩
  · have hzL : leftNbr S x < (z : WithBot ℝ) :=
      lt_trans (leftNbr_lt S x) (WithBot.coe_lt_coe.2 hgt)
    have hR : ¬ (z : WithTop ℝ) < rightNbr S x := fun h' => h ⟨hzL, h'⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, rightNbr S x = (a : WithTop ℝ) := by
      cases hh : rightNbr S x using WithTop.recTopCoe with
      | top => rw [hh] at hR; exact absurd (WithTop.coe_lt_top z) hR
      | coe a => exact ⟨a, rfl⟩
    obtain ⟨haS, hxa⟩ := rightNbr_mem ha
    rw [ha] at hR
    have haz : a < z := lt_of_le_of_ne (WithTop.coe_le_coe.1 (not_lt.1 hR)) (fun e => hz (e ▸ haS))
    rw [rightNbr_erase_of_not_lt S (not_lt.2 hgt.le)]
    congr 1
    apply leftNbr_eq_of
    · intro b hb hbz; exact leftNbr_le S z (Finset.mem_of_mem_erase hb) hbz
    · intro c hc
      obtain ⟨hcS, hcz⟩ := leftNbr_mem hc
      have hac : a ≤ c := WithBot.coe_le_coe.1 (hc ▸ leftNbr_le S z haS haz)
      exact ⟨Finset.mem_erase.2 ⟨(lt_of_lt_of_le hxa hac).ne', hcS⟩, hcz⟩

/-- Lemma A: a witness of the final test is an `ϵ`-equilibrium. -/
theorem eps_of_RHS {R : ℝ} (V : VoterMeasure R) (Q P : Set ℝ) (ε : ℝ) (k : ℕ) (s : ℝ)
    (r : WithTop ℝ) (mu md : ℝ) (h : RHSPred V.μ Q P ε k ⊥ s r mu md) :
    ∃ S : Finset ℝ, IsProfile P (k + 1) S ∧ IsEpsEq V.μ Q 0 ε S := by
  obtain ⟨h1, T, hTP, hcard, -, -, ha, hb, hc⟩ := h
  simp only [botSet_bot, Finset.union_empty] at ha hb hc
  refine ⟨T, ⟨hTP, hcard⟩, ?_⟩
  intro s0 hs0 s' hs'Q hs'T _
  by_cases hbtw : leftNbr T s0 < (s' : WithBot ℝ) ∧ (s' : WithTop ℝ) < rightNbr T s0
  · obtain ⟨e1, e2⟩ := nbrs_erase_between T hs0 hbtw.1 hbtw.2
    rw [utilSet_insert_self, e1, e2]
    have := ha s0 hs0 s' hs'Q hbtw
    linarith
  · rw [utilSet_erase_outside V.μ T hs0 hs'T hbtw]
    have := hc s' hs'Q bot_le hs'T
    have := hb s0 hs0
    linarith

lemma isPNE_iff_eps (μ : Measure ℝ) (Pc : Set ℝ) (S : Finset ℝ) :
    IsPNE μ Pc S ↔ IsEpsEq μ Pc 0 0 S := by
  unfold IsPNE IsEpsEq
  constructor
  · intro h s hs s' hs' hs'S _; have := h s hs s' hs' hs'S; linarith
  · intro h s hs s' hs' hs'S
    have := h s hs s' hs' hs'S (fun t _ _ => abs_nonneg _); linarith

/-- Lemma B: an `ϵ`-equilibrium yields a witness of the final test (finite candidate set). -/
theorem RHS_of_eps {R : ℝ} (V : VoterMeasure R) (P : Finset ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (S : Finset ℝ) (hSP : (↑S : Set ℝ) ⊆ ↑P) (hne : S.Nonempty)
    (h : IsEpsEq V.μ ↑P 0 ε S) :
    ∃ mu md, mu ∈ Vset V.μ ↑P ∧ md ∈ Vset V.μ ↑P ∧
      RHSPred V.μ ↑P ↑P ε (S.card - 1) ⊥ (S.min' hne) (rightNbr S (S.min' hne)) mu md := by
  obtain ⟨s1, hs1, hmin⟩ := Finset.exists_min_image S (fun s => utilSet V.μ S s) hne
  set mu := utilSet V.μ S s1
  have hmuV : mu ∈ Vset V.μ ↑P := ⟨S, hSP, s1, hs1, rfl⟩
  -- deviations into `P \ S`
  have hdev : ∀ z ∈ P, z ∉ S → utilSet V.μ (insert z S) z ≤ mu + ε := by
    intro z hzP hzS
    have h1 := utilSet_insert_anti V (Finset.erase_subset s1 S) z
    have h2 := h s1 hs1 z hzP hzS (fun t _ _ => abs_nonneg _)
    linarith
  obtain ⟨md, hmdV, hmd1, hmd2⟩ : ∃ md, md ∈ Vset V.μ ↑P ∧ md - ε ≤ mu ∧
      ∀ z ∈ P, z ∉ S → utilSet V.μ (insert z S) z ≤ md := by
    by_cases hZ : (P.filter (· ∉ S)).Nonempty
    · obtain ⟨z0, hz0, hmax⟩ := Finset.exists_max_image _ (fun z => utilSet V.μ (insert z S) z) hZ
      rw [Finset.mem_filter] at hz0
      refine ⟨utilSet V.μ (insert z0 S) z0, ⟨insert z0 S, ?_, z0, Finset.mem_insert_self _ _, rfl⟩,
        by linarith [hdev z0 hz0.1 hz0.2], fun z hz hzS => hmax z (Finset.mem_filter.2 ⟨hz, hzS⟩)⟩
      intro x hx
      rw [Finset.coe_insert] at hx
      rcases hx with rfl | hx
      · exact hz0.1
      · exact hSP hx
    · refine ⟨mu, hmuV, by linarith, fun z hz hzS => absurd ⟨z, Finset.mem_filter.2 ⟨hz, hzS⟩⟩ hZ⟩
  refine ⟨mu, md, hmuV, hmdV, hmd1, S, hSP, by have := hne.card_pos; omega,
    (min_eq_coe_iff S _).2 ⟨S.min'_mem hne, fun b hb => S.min'_le b hb⟩, rfl, ?_, ?_, ?_⟩
  · simp only [botSet_bot, Finset.union_empty]
    intro t ht z hzP ⟨hz1, hz2⟩
    by_cases hzt : z = t
    · subst hzt; show utilSet V.μ S z ≤ _; linarith
    · have hzS : z ∉ S := by
        intro hzS
        rcases lt_or_gt_of_ne hzt with hh | hh
        · have := lt_of_le_of_lt (leftNbr_le S t hzS hh) hz1; exact lt_irrefl _ this
        · have := lt_of_lt_of_le hz2 (rightNbr_le S t hzS hh); exact lt_irrefl _ this
      have := h t ht z hzP hzS (fun t _ _ => abs_nonneg _)
      obtain ⟨e1, e2⟩ := nbrs_erase_between S ht hz1 hz2
      rw [utilSet_insert_self, e1, e2] at this
      linarith
  · simp only [botSet_bot, Finset.union_empty]
    intro t ht; exact hmin t ht
  · simp only [botSet_bot, Finset.union_empty]
    intro z hz _ hzS
    exact hmd2 z hz hzS

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Classical

namespace IntInstance

lemma μ_apply (I : IntInstance) (A : Set ℝ) :
    I.μ A = ∑ p ∈ I.Pv, (I.F p : ENNReal) * A.indicator 1 ((p : ℕ) : ℝ) := by
  simp only [IntInstance.μ, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply,
    smul_eq_mul]

lemma mass_eq (I : IntInstance) (A : Set ℝ) :
    massOf I.μ A = ∑ p ∈ I.Pv, (I.F p : ℝ) * (if ((p : ℕ) : ℝ) ∈ A then 1 else 0) := by
  unfold massOf
  rw [μ_apply, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro p _
    by_cases h : ((p : ℕ) : ℝ) ∈ A <;> simp [h]
  · intro p _
    by_cases h : ((p : ℕ) : ℝ) ∈ A <;> simp [h]

/-- The integer-voter instance as a voter measure on `[0, R]`. -/
def toVM (I : IntInstance) : VoterMeasure (I.R : ℝ) where
  μ := I.μ
  isFinite := by
    constructor
    rw [μ_apply]
    apply ENNReal.sum_lt_top.2
    intro p _
    apply ENNReal.mul_lt_top (by simp)
    by_cases h : ((p : ℕ) : ℝ) ∈ (Set.univ : Set ℝ) <;> simp [h]
  concentrated := by
    rw [μ_apply]
    apply Finset.sum_eq_zero
    intro p hp
    have : ((p : ℕ) : ℝ) ∉ (Set.Icc (0 : ℝ) I.R)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_not]
      exact ⟨by positivity, by exact_mod_cast I.Pv_le p hp⟩
    simp [this]
  R_pos := by have := I.R_pos; exact_mod_cast this

@[simp] lemma toVM_μ (I : IntInstance) : I.toVM.μ = I.μ := rfl

end IntInstance

/-- The weight of a voter at `x` in the region of `z` with neighbours `l`, `r`. -/
def wt (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) (x : ℝ) : ℝ :=
  (if x ∈ region (lowerBd l z) (upperBd z r) then 1 else 0) -
    (if lowerBd l z = (x : WithBot ℝ) then 1 / 2 else 0) -
    (if upperBd z r = (x : WithTop ℝ) then 1 / 2 else 0)

lemma utilTriple_int (I : IntInstance) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    utilTriple I.μ l z r = ∑ p ∈ I.Pv, (I.F p : ℝ) * wt l z r ((p : ℕ) : ℝ) := by
  unfold utilTriple wt
  have hA : atomBot I.μ (lowerBd l z) = ∑ p ∈ I.Pv, (I.F p : ℝ) *
      (if lowerBd l z = (((p : ℕ) : ℝ) : WithBot ℝ) then 1 else 0) := by
    cases h : lowerBd l z using WithBot.recBotCoe with
    | bot => simp only [atomBot, botElim, WithBot.bot_ne_coe, if_false, mul_zero,
        Finset.sum_const_zero]; rfl
    | coe a =>
      show massOf I.μ {a} = _
      rw [I.mass_eq]
      apply Finset.sum_congr rfl
      intro p _
      simp [eq_comm]
  have hB : atomTop I.μ (upperBd z r) = ∑ p ∈ I.Pv, (I.F p : ℝ) *
      (if upperBd z r = (((p : ℕ) : ℝ) : WithTop ℝ) then 1 else 0) := by
    cases h : upperBd z r using WithTop.recTopCoe with
    | top => simp only [atomTop, topElim, WithTop.top_ne_coe, if_false, mul_zero,
        Finset.sum_const_zero]; rfl
    | coe a =>
      show massOf I.μ {a} = _
      rw [I.mass_eq]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hh : a = ((p : ℕ) : ℝ)
      · subst hh; simp
      · rw [if_neg (fun e => hh e.symm), if_neg]
        intro e; exact hh (by exact_mod_cast e)
  rw [I.mass_eq, hA, hB, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> ring

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-! ## Reflection-equivariant maps of the line -/

/-- Distance-type coordinate: the fractional part, measured from the nearest even integer below
(`⌊x⌋` even) or from the odd integer above. -/
def dEven (x : ℝ) : ℝ := if Even ⌊x⌋ then Int.fract x else 1 - Int.fract x

/-- The map `Φ_h`: on `[n, n+1)` with `n` even, `n + t ↦ n + h t`; with `n` odd,
`n + t ↦ n + 1 - h (1 - t)`. -/
def PhiMap (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if Even ⌊x⌋ then ⌊x⌋ + h (Int.fract x) else ⌊x⌋ + 1 - h (1 - Int.fract x)

structure GoodH (h : ℝ → ℝ) : Prop where
  mono : StrictMonoOn h (Set.Icc 0 1)
  zero : h 0 = 0
  one : h 1 = 1

lemma floor_refl (p : ℤ) (x : ℝ) (hx : Int.fract x ≠ 0) :
    ⌊2 * (p : ℝ) - x⌋ = 2 * p - ⌊x⌋ - 1 ∧ Int.fract (2 * (p : ℝ) - x) = 1 - Int.fract x := by
  have h0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
  have h1 := Int.fract_lt_one x
  have hxx := Int.floor_add_fract x
  have hfl : ⌊2 * (p : ℝ) - x⌋ = 2 * p - ⌊x⌋ - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  refine ⟨hfl, ?_⟩
  rw [← Int.self_sub_floor, hfl]; push_cast; linarith

namespace GoodH

variable {h : ℝ → ℝ} (H : GoodH h)
include H

lemma nonneg {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ h t := by
  rcases ht.1.eq_or_lt with e | e
  · subst e; rw [H.zero]
  · rw [← H.zero]; exact (H.mono ⟨le_rfl, zero_le_one⟩ ht e).le

lemma pos {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) : 0 < h t := by
  rw [← H.zero]; exact H.mono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ ht.1

lemma lt_one {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) : h t < 1 := by
  rw [← H.one]; exact H.mono ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2

lemma le_one {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : h t ≤ 1 := by
  rcases ht.2.eq_or_lt with e | e
  · subst e; rw [H.one]
  · exact (H.lt_one ⟨ht.1, e⟩).le

/-- `Φ_h(x)` lies in `[⌊x⌋, ⌊x⌋ + 1)` and equals `⌊x⌋` iff `x` is an integer. -/
lemma phi_floor (x : ℝ) : (⌊x⌋ : ℝ) ≤ PhiMap h x ∧ PhiMap h x < ⌊x⌋ + 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold PhiMap
  split_ifs
  · exact ⟨by linarith [H.nonneg ⟨h0, h1.le⟩], by linarith [H.lt_one ⟨h0, h1⟩]⟩
  · have a1 := H.le_one (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
    have a2 := H.pos (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩

lemma phi_strictMono : StrictMono (PhiMap h) := by
  intro x y hxy
  rcases (Int.floor_mono hxy.le).lt_or_eq with hlt | heq
  · have h1 := (H.phi_floor x).2
    have h2 := (H.phi_floor y).1
    have : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast hlt
    linarith
  · have hf : Int.fract x < Int.fract y := by
      unfold Int.fract; rw [heq]; linarith
    have h0x := Int.fract_nonneg x
    have h1y := Int.fract_lt_one y
    unfold PhiMap
    rw [heq]
    split_ifs
    · have := H.mono ⟨h0x, by linarith⟩ ⟨by linarith, h1y.le⟩ hf
      linarith
    · have := H.mono (a := 1 - Int.fract y) (b := 1 - Int.fract x) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
      linarith

lemma phi_int (n : ℤ) : PhiMap h n = n := by
  unfold PhiMap
  simp only [Int.floor_intCast, Int.fract_intCast, sub_zero]
  split_ifs
  · rw [H.zero]; ring
  · rw [H.one]; ring

lemma phi_refl (p : ℤ) (x : ℝ) : PhiMap h (2 * (p : ℝ) - x) = 2 * p - PhiMap h x := by
  by_cases hx : Int.fract x = 0
  · have hxint : x = (⌊x⌋ : ℝ) := by
      have := Int.floor_add_fract x; rw [hx, add_zero] at this; exact this.symm
    rw [hxint]
    have : 2 * (p : ℝ) - (⌊x⌋ : ℝ) = ((2 * p - ⌊x⌋ : ℤ) : ℝ) := by push_cast; ring
    rw [this, H.phi_int, H.phi_int]; push_cast; ring
  · obtain ⟨hfl, hfr⟩ := floor_refl p x hx
    unfold PhiMap
    rw [hfl, hfr]
    have hpar : Even (2 * p - ⌊x⌋ - 1) ↔ ¬ Even ⌊x⌋ := by
      rw [Int.even_sub_one, Int.even_sub]
      simp [Int.even_mul]
    by_cases he : Even ⌊x⌋
    · have : ¬ Even (2 * p - ⌊x⌋ - 1) := by rw [hpar]; exact not_not.2 he
      simp only [this, he, if_false, if_true]
      push_cast; ring_nf
    · have : Even (2 * p - ⌊x⌋ - 1) := hpar.2 he
      simp only [this, he, if_false, if_true]
      push_cast; ring_nf

lemma dEven_phi (x : ℝ) : dEven (PhiMap h x) = h (dEven x) := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  by_cases he : Even ⌊x⌋
  · have hv : PhiMap h x = ⌊x⌋ + h (Int.fract x) := by simp [PhiMap, he]
    have hlt := H.lt_one ⟨h0, h1⟩
    have hnn := H.nonneg ⟨h0, h1.le⟩
    have hfl : ⌊PhiMap h x⌋ = ⌊x⌋ := by
      rw [hv, Int.floor_eq_iff]; constructor <;> linarith
    have hfr : Int.fract (PhiMap h x) = h (Int.fract x) := by
      rw [← Int.self_sub_floor, hfl, hv]; ring
    simp [dEven, hfl, hfr, he]
  · by_cases ht : Int.fract x = 0
    · have hv : PhiMap h x = ⌊x⌋ := by simp [PhiMap, he, ht, H.one]
      have hfl : ⌊PhiMap h x⌋ = ⌊x⌋ := by rw [hv, Int.floor_intCast]
      have hfr : Int.fract (PhiMap h x) = 0 := by rw [hv, Int.fract_intCast]
      simp [dEven, hfl, hfr, he, ht, H.one]
    · have hpos : 0 < Int.fract x := lt_of_le_of_ne h0 (Ne.symm ht)
      have hv : PhiMap h x = ⌊x⌋ + 1 - h (1 - Int.fract x) := by simp [PhiMap, he]
      have a1 := H.lt_one (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
      have a2 := H.pos (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
      have hfl : ⌊PhiMap h x⌋ = ⌊x⌋ := by
        rw [hv, Int.floor_eq_iff]; constructor <;> linarith
      have hfr : Int.fract (PhiMap h x) = 1 - h (1 - Int.fract x) := by
        rw [← Int.self_sub_floor, hfl, hv]; ring
      simp [dEven, hfl, hfr, he]

lemma dEven_mem (x : ℝ) : dEven x ∈ Set.Icc (0:ℝ) 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold dEven; split_ifs <;> constructor <;> linarith

end GoodH

lemma dEven_mem (x : ℝ) : dEven x ∈ Set.Icc (0:ℝ) 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold dEven; split_ifs <;> constructor <;> linarith

/-- If `h' ∘ h = id` on `[0, 1]`, then `Φ_{h'} ∘ Φ_h = id`. -/
lemma phi_inv {h h' : ℝ → ℝ} (H : GoodH h) (H' : GoodH h')
    (hinv : ∀ t ∈ Set.Icc (0:ℝ) 1, h' (h t) = t) (x : ℝ) : PhiMap h' (PhiMap h x) = x := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  by_cases he : Even ⌊x⌋
  · have hv : PhiMap h x = ⌊x⌋ + h (Int.fract x) := by simp [PhiMap, he]
    have hlt := H.lt_one ⟨h0, h1⟩
    have hnn := H.nonneg ⟨h0, h1.le⟩
    have hfl : ⌊PhiMap h x⌋ = ⌊x⌋ := by
      rw [hv, Int.floor_eq_iff]; constructor <;> linarith
    have hfr : Int.fract (PhiMap h x) = h (Int.fract x) := by
      rw [← Int.self_sub_floor, hfl, hv]; ring
    rw [show PhiMap h' (PhiMap h x) = if Even ⌊PhiMap h x⌋ then (⌊PhiMap h x⌋ : ℝ) +
        h' (Int.fract (PhiMap h x)) else ⌊PhiMap h x⌋ + 1 - h' (1 - Int.fract (PhiMap h x)) from rfl,
      hfl, hfr]
    simp only [he, if_true]
    rw [hinv _ ⟨h0, h1.le⟩]
    exact Int.floor_add_fract x
  · by_cases ht : Int.fract x = 0
    · have hv : PhiMap h x = ⌊x⌋ := by simp [PhiMap, he, ht, H.one]
      rw [hv, H'.phi_int]
      have := Int.floor_add_fract x; rw [ht, add_zero] at this; exact this
    · have hpos : 0 < Int.fract x := lt_of_le_of_ne h0 (Ne.symm ht)
      have hv : PhiMap h x = ⌊x⌋ + 1 - h (1 - Int.fract x) := by simp [PhiMap, he]
      have a1 := H.lt_one (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
      have a2 := H.pos (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
      have hfl : ⌊PhiMap h x⌋ = ⌊x⌋ := by
        rw [hv, Int.floor_eq_iff]; constructor <;> linarith
      have hfr : Int.fract (PhiMap h x) = 1 - h (1 - Int.fract x) := by
        rw [← Int.self_sub_floor, hfl, hv]; ring
      rw [show PhiMap h' (PhiMap h x) = if Even ⌊PhiMap h x⌋ then (⌊PhiMap h x⌋ : ℝ) +
          h' (Int.fract (PhiMap h x)) else ⌊PhiMap h x⌋ + 1 - h' (1 - Int.fract (PhiMap h x)) from rfl,
        hfl, hfr]
      simp only [he, if_false]
      rw [show 1 - (1 - h (1 - Int.fract x)) = h (1 - Int.fract x) by ring,
        hinv _ ⟨by linarith, by linarith⟩]
      have := Int.floor_add_fract x
      linarith

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Classical

/-- A map of the line that is strictly increasing and commutes with every reflection in an
integer. -/
structure ReflMap (f : ℝ → ℝ) : Prop where
  mono : StrictMono f
  refl : ∀ (p : ℤ) (x : ℝ), f (2 * (p : ℝ) - x) = 2 * p - f x

namespace ReflMap

variable {f : ℝ → ℝ} (F : ReflMap f)
include F

lemma sum_le_iff (p : ℤ) (a z : ℝ) : f a + f z ≤ 2 * p ↔ a + z ≤ 2 * p := by
  have := F.mono.le_iff_le (a := z) (b := 2 * (p : ℝ) - a)
  rw [F.refl] at this
  constructor
  · intro h; have := this.1 (by linarith); linarith
  · intro h; have := this.2 (by linarith); linarith

lemma sum_eq_iff (p : ℤ) (a z : ℝ) : f a + f z = 2 * p ↔ a + z = 2 * p := by
  have := F.mono.injective.eq_iff (a := z) (b := 2 * (p : ℝ) - a)
  rw [F.refl] at this
  constructor
  · intro h; have := this.1 (by linarith); linarith
  · intro h; have := this.2 (by linarith); linarith

lemma lowerBd_le_iff (p : ℤ) (l : WithBot ℝ) (z : ℝ) :
    lowerBd (WithBot.map f l) (f z) ≤ (((p : ℝ)) : WithBot ℝ) ↔ lowerBd l z ≤ ((p : ℝ) : WithBot ℝ) := by
  cases l using WithBot.recBotCoe with
  | bot => exact Iff.rfl
  | coe a =>
    simp only [WithBot.map_coe]
    show (((mid (f a) (f z) : ℝ)) : WithBot ℝ) ≤ _ ↔ (((mid a z : ℝ)) : WithBot ℝ) ≤ _
    rw [WithBot.coe_le_coe, WithBot.coe_le_coe]
    unfold mid
    have := F.sum_le_iff p a z
    constructor <;> intro h <;> [have := this.1 (by linarith); have := this.2 (by linarith)] <;> linarith

lemma lowerBd_eq_iff (p : ℤ) (l : WithBot ℝ) (z : ℝ) :
    lowerBd (WithBot.map f l) (f z) = (((p : ℝ)) : WithBot ℝ) ↔ lowerBd l z = ((p : ℝ) : WithBot ℝ) := by
  cases l using WithBot.recBotCoe with
  | bot => exact Iff.rfl
  | coe a =>
    simp only [WithBot.map_coe]
    show (((mid (f a) (f z) : ℝ)) : WithBot ℝ) = _ ↔ (((mid a z : ℝ)) : WithBot ℝ) = _
    rw [WithBot.coe_inj, WithBot.coe_inj]
    unfold mid
    have := F.sum_eq_iff p a z
    constructor <;> intro h <;> [have := this.1 (by linarith); have := this.2 (by linarith)] <;> linarith

lemma le_upperBd_iff (p : ℤ) (r : WithTop ℝ) (z : ℝ) :
    (((p : ℝ)) : WithTop ℝ) ≤ upperBd (f z) (WithTop.map f r) ↔ ((p : ℝ) : WithTop ℝ) ≤ upperBd z r := by
  cases r using WithTop.recTopCoe with
  | top => exact Iff.rfl
  | coe b =>
    simp only [WithTop.map_coe]
    show _ ≤ (((mid (f z) (f b) : ℝ)) : WithTop ℝ) ↔ _ ≤ (((mid z b : ℝ)) : WithTop ℝ)
    rw [WithTop.coe_le_coe, WithTop.coe_le_coe]
    unfold mid
    have h1 := F.sum_le_iff p z b
    have h2 := F.sum_eq_iff p z b
    constructor
    · intro h
      by_contra hc
      have : f z + f b < 2 * p := by
        rcases (show z + b < 2 * p by linarith).le.lt_or_eq with hh | hh
        · exact lt_of_le_of_ne (h1.2 hh.le) (fun e => by have := h2.1 e; linarith)
        · linarith
      linarith
    · intro h
      by_contra hc
      have : z + b < 2 * p := by
        rcases (show f z + f b < 2 * p by linarith).le.lt_or_eq with hh | hh
        · exact lt_of_le_of_ne (h1.1 hh.le) (fun e => by have := h2.2 e; linarith)
        · linarith
      linarith

lemma upperBd_eq_iff (p : ℤ) (r : WithTop ℝ) (z : ℝ) :
    upperBd (f z) (WithTop.map f r) = (((p : ℝ)) : WithTop ℝ) ↔ upperBd z r = ((p : ℝ) : WithTop ℝ) := by
  cases r using WithTop.recTopCoe with
  | top => exact Iff.rfl
  | coe b =>
    simp only [WithTop.map_coe]
    show (((mid (f z) (f b) : ℝ)) : WithTop ℝ) = _ ↔ (((mid z b : ℝ)) : WithTop ℝ) = _
    rw [WithTop.coe_inj, WithTop.coe_inj]
    unfold mid
    have := F.sum_eq_iff p z b
    constructor <;> intro h <;> [have := this.1 (by linarith); have := this.2 (by linarith)] <;> linarith

lemma wt_map (p : ℤ) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    wt (WithBot.map f l) (f z) (WithTop.map f r) (p : ℝ) = wt l z r (p : ℝ) := by
  unfold wt
  have e1 : ((p : ℝ) ∈ region (lowerBd (WithBot.map f l) (f z)) (upperBd (f z) (WithTop.map f r))) ↔
      ((p : ℝ) ∈ region (lowerBd l z) (upperBd z r)) := by
    rw [mem_region, mem_region, F.lowerBd_le_iff, F.le_upperBd_iff]
  rw [if_congr e1 rfl rfl, if_congr (F.lowerBd_eq_iff p l z) rfl rfl,
    if_congr (F.upperBd_eq_iff p r z) rfl rfl]

lemma utilTriple_map (I : IntInstance) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    utilTriple I.μ (WithBot.map f l) (f z) (WithTop.map f r) = utilTriple I.μ l z r := by
  rw [utilTriple_int, utilTriple_int]
  apply Finset.sum_congr rfl
  intro p _
  have := F.wt_map (p : ℤ) l z r
  push_cast at this
  rw [this]

lemma leftNbr_image (S : Finset ℝ) (x : ℝ) :
    leftNbr (S.image f) (f x) = WithBot.map f (leftNbr S x) := by
  apply leftNbr_eq_of
  · intro b hb hbx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    have hcx : c < x := F.mono.lt_iff_lt.1 hbx
    have := leftNbr_le S x hc hcx
    cases h : leftNbr S x using WithBot.recBotCoe with
    | bot => rw [h] at this; exact absurd this (by simp)
    | coe a =>
      rw [h] at this
      simp only [WithBot.map_coe, WithBot.coe_le_coe] at this ⊢
      exact F.mono.monotone this
  · intro a' ha'
    cases h : leftNbr S x using WithBot.recBotCoe with
    | bot => rw [h] at ha'; simp at ha'
    | coe a =>
      rw [h, WithBot.map_coe] at ha'
      have := WithBot.coe_injective ha'
      subst this
      obtain ⟨haS, hax⟩ := leftNbr_mem h
      exact ⟨Finset.mem_image_of_mem f haS, F.mono hax⟩

lemma rightNbr_image (S : Finset ℝ) (x : ℝ) :
    rightNbr (S.image f) (f x) = WithTop.map f (rightNbr S x) := by
  apply rightNbr_eq_of
  · intro b hb hbx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    have hcx : x < c := F.mono.lt_iff_lt.1 hbx
    have := rightNbr_le S x hc hcx
    cases h : rightNbr S x using WithTop.recTopCoe with
    | top => rw [h] at this; exact absurd this (by simp)
    | coe a =>
      rw [h] at this
      simp only [WithTop.map_coe, WithTop.coe_le_coe] at this ⊢
      exact F.mono.monotone this
  · intro a' ha'
    cases h : rightNbr S x using WithTop.recTopCoe with
    | top => rw [h] at ha'; simp at ha'
    | coe a =>
      rw [h, WithTop.map_coe] at ha'
      have := WithTop.coe_injective ha'
      subst this
      obtain ⟨haS, hax⟩ := rightNbr_mem h
      exact ⟨Finset.mem_image_of_mem f haS, F.mono hax⟩

lemma utilSet_image (I : IntInstance) (S : Finset ℝ) (x : ℝ) :
    utilSet I.μ (S.image f) (f x) = utilSet I.μ S x := by
  unfold utilSet
  rw [F.leftNbr_image, F.rightNbr_image, F.utilTriple_map]

/-- Transfer of an equilibrium along a reflection-equivariant bijection fixing `0` and `R`. -/
theorem pne_image (I : IntInstance) (g : ℝ → ℝ) (hfg : ∀ y, f (g y) = y)
    (hf0 : f 0 = 0) (hfR : f (I.R : ℝ) = I.R) (S : Finset ℝ) (h : IsPNE I.μ I.Pc S) :
    IsPNE I.μ I.Pc (S.image f) := by
  intro s' hs' y hy hyn
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
  set x := g y
  have hfx : f x = y := hfg y
  have hx : x ∈ I.Pc := by
    have h1 : f 0 ≤ f x := by rw [hf0, hfx]; exact hy.1
    have h2 : f x ≤ f I.R := by rw [hfR, hfx]; exact hy.2
    exact ⟨F.mono.le_iff_le.1 h1, F.mono.le_iff_le.1 h2⟩
  have hxn : x ∉ S := fun hxS => hyn (hfx ▸ Finset.mem_image_of_mem f hxS)
  have key := h s hs x hx hxn
  have e : insert y ((S.image f).erase (f s)) = (insert x (S.erase s)).image f := by
    rw [Finset.image_insert, Finset.image_erase F.mono.injective, hfx]
  rw [e, ← hfx, F.utilSet_image, F.utilSet_image]
  exact key

end ReflMap

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Classical

/-- The three-piece linear map sending `a ↦ b`, fixing `0` and every point `≥ c`. -/
def Emap (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ a then x * (b / a) else if x ≤ c then b + (x - a) * ((c - b) / (c - a)) else x

section Emap

variable {a b c : ℝ} (ha : 0 < a) (hac : a < c) (hb : 0 < b) (hbc : b < c)
include ha hac hb hbc

lemma Emap_piece1 {x : ℝ} (hx : x ≤ a) : Emap a b c x = x * (b / a) ∧ Emap a b c x ≤ b := by
  refine ⟨by simp [Emap, hx], ?_⟩
  simp only [Emap, hx, if_true]
  have : x * (b / a) ≤ a * (b / a) := mul_le_mul_of_nonneg_right hx (by positivity)
  rwa [mul_div_cancel₀ b ha.ne'] at this

lemma Emap_piece2 {x : ℝ} (hx1 : a < x) (hx2 : x ≤ c) :
    Emap a b c x = b + (x - a) * ((c - b) / (c - a)) ∧ b < Emap a b c x ∧ Emap a b c x ≤ c := by
  have e : Emap a b c x = b + (x - a) * ((c - b) / (c - a)) := by
    simp [Emap, not_le.2 hx1, hx2]
  refine ⟨e, ?_, ?_⟩
  · rw [e]; have : 0 < (x - a) * ((c - b) / (c - a)) := mul_pos (by linarith)
      (div_pos (by linarith) (by linarith))
    linarith
  · rw [e]
    have : (x - a) * ((c - b) / (c - a)) ≤ (c - a) * ((c - b) / (c - a)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) (by linarith))
    rw [mul_div_cancel₀ _ (show c - a ≠ 0 by linarith)] at this
    linarith

lemma Emap_piece3 {x : ℝ} (hx : c < x) : Emap a b c x = x := by
  simp [Emap, not_le.2 hx, not_le.2 (hac.trans hx)]

lemma Emap_strictMono : StrictMono (Emap a b c) := by
  intro x y hxy
  have hs1 : 0 < b / a := div_pos hb ha
  have hs2 : 0 < (c - b) / (c - a) := div_pos (by linarith) (by linarith)
  by_cases hx1 : x ≤ a
  · obtain ⟨ex, -⟩ := Emap_piece1 ha hac hb hbc hx1
    by_cases hy1 : y ≤ a
    · obtain ⟨ey, -⟩ := Emap_piece1 ha hac hb hbc hy1
      rw [ex, ey]; exact mul_lt_mul_of_pos_right hxy hs1
    · have h1 := (Emap_piece1 ha hac hb hbc hx1).2
      by_cases hy2 : y ≤ c
      · have := (Emap_piece2 ha hac hb hbc (not_le.1 hy1) hy2).2.1; linarith
      · rw [Emap_piece3 ha hac hb hbc (not_le.1 hy2)]; linarith [not_le.1 hy2]
  · by_cases hx2 : x ≤ c
    · obtain ⟨ex, -, hxc⟩ := Emap_piece2 ha hac hb hbc (not_le.1 hx1) hx2
      by_cases hy2 : y ≤ c
      · obtain ⟨ey, -, -⟩ := Emap_piece2 ha hac hb hbc (by linarith [not_le.1 hx1]) hy2
        rw [ex, ey]
        have := mul_lt_mul_of_pos_right (show x - a < y - a by linarith) hs2
        linarith
      · rw [Emap_piece3 ha hac hb hbc (not_le.1 hy2)]; linarith [not_le.1 hy2]
    · rw [Emap_piece3 ha hac hb hbc (not_le.1 hx2), Emap_piece3 ha hac hb hbc (by linarith [not_le.1 hx2])]
      exact hxy

lemma Emap_inv (x : ℝ) : Emap b a c (Emap a b c x) = x := by
  by_cases hx1 : x ≤ a
  · obtain ⟨ex, hle⟩ := Emap_piece1 ha hac hb hbc hx1
    rw [(Emap_piece1 hb hbc ha hac hle).1, ex]
    field_simp
  · by_cases hx2 : x ≤ c
    · obtain ⟨ex, hlt, hle⟩ := Emap_piece2 ha hac hb hbc (not_le.1 hx1) hx2
      rw [(Emap_piece2 hb hbc ha hac hlt hle).1, ex]
      have h1 : c - a ≠ 0 := by linarith
      have h2 : c - b ≠ 0 := by linarith
      field_simp
      ring
    · rw [Emap_piece3 ha hac hb hbc (not_le.1 hx2), Emap_piece3 hb hbc ha hac (not_le.1 hx2)]

lemma Emap_goodH (hc1 : c ≤ 1) : GoodH (Emap a b c) := by
  refine ⟨(Emap_strictMono ha hac hb hbc).strictMonoOn _, ?_, ?_⟩
  · rw [(Emap_piece1 ha hac hb hbc ha.le).1]; ring
  · rcases hc1.lt_or_eq with h | h
    · exact Emap_piece3 ha hac hb hbc h
    · subst h
      rw [(Emap_piece2 ha hac hb hbc hac le_rfl).1]
      have h1 : (1:ℝ) - a ≠ 0 := by linarith
      field_simp
      ring

lemma Emap_fix {x : ℝ} (hx : c ≤ x) : Emap a b c x = x := by
  rcases hx.lt_or_eq with h | h
  · exact Emap_piece3 ha hac hb hbc h
  · subst h
    rw [(Emap_piece2 ha hac hb hbc hac le_rfl).1]
    have h1 : c - a ≠ 0 := by linarith
    field_simp
    ring

end Emap

lemma GoodH.reflMap {h : ℝ → ℝ} (H : GoodH h) : ReflMap (PhiMap h) :=
  ⟨H.phi_strictMono, H.phi_refl⟩

/-- The `(0,1)`-valued distance types of a profile. -/
def Dset (S : Finset ℝ) : Finset ℝ := (S.image dEven).filter (fun t => 0 < t ∧ t < 1)

lemma mem_Dset {S : Finset ℝ} {t : ℝ} : t ∈ Dset S ↔ (∃ s ∈ S, dEven s = t) ∧ 0 < t ∧ t < 1 := by
  simp [Dset, and_assoc]

lemma mem_Dset_image {h : ℝ → ℝ} (H : GoodH h) (S : Finset ℝ) (t : ℝ) :
    t ∈ Dset (S.image (PhiMap h)) ↔ ∃ t0 ∈ Dset S, t = h t0 := by
  rw [mem_Dset]
  constructor
  · rintro ⟨⟨s', hs', rfl⟩, h0, h1⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
    rw [H.dEven_phi] at h0 h1 ⊢
    have hm := dEven_mem s
    refine ⟨dEven s, mem_Dset.2 ⟨⟨s, hs, rfl⟩, ?_, ?_⟩, rfl⟩
    · rcases hm.1.eq_or_lt with e | e
      · rw [← e, H.zero] at h0; exact absurd h0 (lt_irrefl _)
      · exact e
    · rcases hm.2.eq_or_lt with e | e
      · rw [e, H.one] at h1; exact absurd h1 (lt_irrefl _)
      · exact e
  · rintro ⟨t0, ht0, rfl⟩
    obtain ⟨⟨s, hs, rfl⟩, h0, h1⟩ := mem_Dset.1 ht0
    refine ⟨⟨PhiMap h s, Finset.mem_image_of_mem _ hs, H.dEven_phi s⟩, H.pos ⟨h0, h1.le⟩,
      H.lt_one ⟨h0.le, h1⟩⟩

lemma Dset_card_le (S : Finset ℝ) : (Dset S).card ≤ S.card :=
  le_trans (Finset.card_filter_le _ _) Finset.card_image_le

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Classical

/-- One step: apply `Φ_E` with `E = Emap a b c`. -/
lemma step_transfer (I : IntInstance) (m : ℕ) {a b c : ℝ} (ha : 0 < a) (hac : a < c) (hb : 0 < b)
    (hbc : b < c) (hc1 : c ≤ 1) (S : Finset ℝ) (hP : IsProfile I.Pc m S) (hN : IsPNE I.μ I.Pc S) :
    IsProfile I.Pc m (S.image (PhiMap (Emap a b c))) ∧
      IsPNE I.μ I.Pc (S.image (PhiMap (Emap a b c))) := by
  have H := Emap_goodH ha hac hb hbc hc1
  have H' := Emap_goodH hb hbc ha hac hc1
  have F := H.reflMap
  have hfg : ∀ y, PhiMap (Emap a b c) (PhiMap (Emap b a c) y) = y :=
    phi_inv H' H (fun t _ => Emap_inv hb hbc ha hac t)
  have hf0 : PhiMap (Emap a b c) 0 = 0 := by exact_mod_cast H.phi_int 0
  have hfR : PhiMap (Emap a b c) (I.R : ℝ) = I.R := by exact_mod_cast H.phi_int (I.R : ℤ)
  refine ⟨⟨?_, ?_⟩, F.pne_image I _ hfg hf0 hfR S hN⟩
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
    have h := hP.1 hs
    constructor
    · rw [← hf0]; exact F.mono.monotone h.1
    · rw [← hfR]; exact F.mono.monotone h.2
  · rw [Finset.card_image_of_injective _ F.mono.injective]; exact hP.2

theorem place_values (I : IntInstance) (m : ℕ) : ∀ i : ℕ, ∀ c : ℝ, 0 < c → c ≤ 1 →
    (i : ℝ) / 2 ^ m < c → ∀ S : Finset ℝ, IsProfile I.Pc m S → IsPNE I.μ I.Pc S →
    ((Dset S).filter (· < c)).card ≤ i →
    ∃ S' : Finset ℝ, IsProfile I.Pc m S' ∧ IsPNE I.μ I.Pc S' ∧
      (∀ t ∈ Dset S', t < c → ∃ k : ℕ, 1 ≤ k ∧ k ≤ i ∧ t = k / 2 ^ m) ∧
      (∀ t ∈ Dset S', c ≤ t → t ∈ Dset S) := by
  intro i
  induction i with
  | zero =>
    intro c _ _ _ S hP hN hcard
    refine ⟨S, hP, hN, ?_, fun t ht _ => ht⟩
    intro t ht htc
    have : ((Dset S).filter (· < c)).card = 0 := by omega
    rw [Finset.card_eq_zero] at this
    have hmem : t ∈ (Dset S).filter (· < c) := Finset.mem_filter.2 ⟨ht, htc⟩
    rw [this] at hmem
    exact absurd hmem (Finset.notMem_empty t)
  | succ i ih =>
    intro c hc0 hc1 hic S hP hN hcard
    set X := (Dset S).filter (· < c) with hX
    by_cases hXe : X.Nonempty
    · set a := X.max' hXe
      have haX : a ∈ X := X.max'_mem hXe
      have ha0 : 0 < a := (mem_Dset.1 (Finset.mem_filter.1 haX).1).2.1
      have hac : a < c := (Finset.mem_filter.1 haX).2
      set b : ℝ := ((i + 1 : ℕ) : ℝ) / 2 ^ m with hbdef
      have hb0 : 0 < b := by positivity
      have hbc : b < c := hic
      obtain ⟨hP1, hN1⟩ := step_transfer I m ha0 hac hb0 hbc hc1 S hP hN
      set S1 := S.image (PhiMap (Emap a b c))
      have H := Emap_goodH ha0 hac hb0 hbc hc1
      have hEmono := Emap_strictMono ha0 hac hb0 hbc
      have hEa : Emap a b c a = b := by
        rw [(Emap_piece1 ha0 hac hb0 hbc le_rfl).1]; field_simp
      have hib : (i : ℝ) / 2 ^ m < b := by
        rw [hbdef]; apply div_lt_div_of_pos_right _ (by positivity); push_cast; linarith
      have hcard1 : ((Dset S1).filter (· < b)).card ≤ i := by
        have hsub : (Dset S1).filter (· < b) ⊆ (X.erase a).image (Emap a b c) := by
          intro t ht
          rw [Finset.mem_filter, mem_Dset_image H] at ht
          obtain ⟨⟨t0, ht0, rfl⟩, htb⟩ := ht
          have ht0a : t0 < a := by
            have : Emap a b c t0 < Emap a b c a := by rw [hEa]; exact htb
            exact hEmono.lt_iff_lt.1 this
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ht0a.ne,
            Finset.mem_filter.2 ⟨ht0, ht0a.trans hac⟩⟩)
        have := Finset.card_le_card hsub
        have h2 := Finset.card_image_le (s := X.erase a) (f := Emap a b c)
        rw [Finset.card_erase_of_mem haX] at h2
        omega
      obtain ⟨S', hP', hN', hlow, hhigh⟩ := ih b hb0 (hbc.le.trans hc1) hib S1 hP1 hN1 hcard1
      refine ⟨S', hP', hN', ?_, ?_⟩
      · intro t ht htc
        by_cases htb : t < b
        · obtain ⟨k, hk1, hk2, hk⟩ := hlow t ht htb
          exact ⟨k, hk1, by omega, hk⟩
        · have ht1 := hhigh t ht (not_lt.1 htb)
          rw [mem_Dset_image H] at ht1
          obtain ⟨t0, ht0, rfl⟩ := ht1
          have h1 : a ≤ t0 := by
            have : Emap a b c a ≤ Emap a b c t0 := by rw [hEa]; exact not_lt.1 htb
            exact hEmono.le_iff_le.1 this
          have h2 : t0 < c := by
            by_contra hcon
            rw [Emap_fix ha0 hac hb0 hbc (not_lt.1 hcon)] at htc
            exact hcon htc
          have h3 : t0 ≤ a := X.le_max' t0 (Finset.mem_filter.2 ⟨ht0, h2⟩)
          have : t0 = a := le_antisymm h3 h1
          rw [this, hEa]
          exact ⟨i + 1, by omega, le_rfl, rfl⟩
      · intro t ht hct
        have ht1 := hhigh t ht (hbc.le.trans hct)
        rw [mem_Dset_image H] at ht1
        obtain ⟨t0, ht0, rfl⟩ := ht1
        have h2 : c ≤ t0 := by
          by_contra hcon
          have : Emap a b c t0 < Emap a b c c := hEmono (not_le.1 hcon)
          rw [Emap_fix ha0 hac hb0 hbc le_rfl] at this
          linarith
        rwa [Emap_fix ha0 hac hb0 hbc h2]
    · refine ⟨S, hP, hN, ?_, fun t ht _ => ht⟩
      intro t ht htc
      exact absurd ⟨t, Finset.mem_filter.2 ⟨ht, htc⟩⟩ hXe

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Classical

lemma mem_chi_of (R m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) R)
    (hd : dEven s = 0 ∨ dEven s = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ dEven s = k / 2 ^ m) :
    s ∈ chi R m := by
  refine ⟨?_, hs⟩
  have hsx := Int.floor_add_fract s
  have h0 := Int.fract_nonneg s
  have h1 := Int.fract_lt_one s
  have hn0 : 0 ≤ ⌊s⌋ := Int.floor_nonneg.2 hs.1
  have hnR : (⌊s⌋ : ℝ) ≤ R := le_trans (Int.floor_le s) hs.2
  have hpow : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  -- the integer `⌊s⌋` as a natural number
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ⌊s⌋ := ⟨⌊s⌋.toNat, Int.toNat_of_nonneg hn0⟩
  have hnR' : n ≤ R := by
    have : ((n : ℤ) : ℝ) ≤ R := by rw [hn]; exact hnR
    exact_mod_cast this
  have hsn : s = (n : ℝ) + Int.fract s := by
    have : (n : ℝ) = (⌊s⌋ : ℝ) := by exact_mod_cast hn
    linarith
  show ∃ x : ℕ, x ≤ R ∧ ∃ k : ℕ, k ≤ 2 * m ∧
    (s = (x : ℝ) + (k : ℝ) / 2 ^ m ∨ s = (x : ℝ) - (k : ℝ) / 2 ^ m)
  by_cases he : Even ⌊s⌋
  · have hdv : dEven s = Int.fract s := by simp [dEven, he]
    rcases hd with hd | hd | ⟨k, hk1, hk2, hk⟩
    · exact ⟨n, hnR', 0, by omega, Or.inl (by rw [hsn, ← hdv, hd]; simp)⟩
    · rw [hdv] at hd; linarith
    · exact ⟨n, hnR', k, by omega, Or.inl (by rw [hsn, ← hdv, hk])⟩
  · have hdv : dEven s = 1 - Int.fract s := by simp [dEven, he]
    rcases hd with hd | hd | ⟨k, hk1, hk2, hk⟩
    · rw [hdv] at hd; linarith
    · rw [hdv] at hd
      exact ⟨n, hnR', 0, by omega, Or.inl (by rw [hsn]; simp; linarith)⟩
    · have hkm : (k : ℝ) / 2 ^ m < 1 := by
        rw [div_lt_one (by positivity)]
        have : (k : ℝ) ≤ m := by exact_mod_cast hk2
        linarith
      have ht : 0 < Int.fract s := by rw [hdv] at hk; linarith
      have hnR2 : n + 1 ≤ R := by
        have : (n : ℝ) < R := by linarith [hs.2]
        have : n < R := by exact_mod_cast this
        omega
      refine ⟨n + 1, hnR2, k, by omega, Or.inr ?_⟩
      rw [hsn]; push_cast; rw [hdv] at hk; linarith

theorem theorem_4' (I : IntInstance) (m : ℕ)
    (h : ∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S) :
    ∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S ∧ ∀ s ∈ S, s ∈ chi I.R m := by
  obtain ⟨S, hP, hN⟩ := h
  have hpow : (m : ℝ) / 2 ^ m < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_two_pow_self
  have hcard : ((Dset S).filter (· < (1:ℝ))).card ≤ m :=
    le_trans (Finset.card_filter_le _ _) (le_trans (Dset_card_le S) hP.2.le)
  obtain ⟨S', hP', hN', hlow, -⟩ := place_values I m m 1 one_pos le_rfl hpow S hP hN hcard
  refine ⟨S', hP', hN', fun s hs => mem_chi_of I.R m s (hP'.1 hs) ?_⟩
  have hm := dEven_mem s
  rcases hm.1.eq_or_lt with e | e
  · exact Or.inl e.symm
  rcases hm.2.eq_or_lt with e' | e'
  · exact Or.inr (Or.inl e')
  right; right
  exact hlow (dEven s) (mem_Dset.2 ⟨⟨s, hs, rfl⟩, e, e'⟩) e'

end HotellingEq


open HotellingEq in
theorem solution (I : IntInstance) (m : ℕ) (h : ∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S) :
    ∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S ∧ ∀ s ∈ S, s ∈ chi I.R m :=
  HotellingEq.theorem_4' I m h
