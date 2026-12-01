-- Prove2me | solution 1 for SampleCRS.AlmostGreedy.count_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:18:14.573173+00:00
-- url     : https://prove2.me/submissions/e7d1c965-8b1b-4934-a101-82da269edc36

import Mathlib
import Definitions.hex_fb.hex_92.Def_SampleCRS_AlmostGreedy_experiment
import Definitions.hex_06.hex_3c.Def_SampleCRS_AlmostGreedy_h
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE
import Definitions.hex_b2.hex_ea.Def_StaticProphetSec_poisE
import Definitions.hex_e5.hex_fc.Def_StaticProphetSec_gamma

namespace Sol_SCRS_count_inclusion
open SampleCRS.AlmostGreedy

/-! ## Part 1: the run as a fold over the active elements -/

/-- Active elements in arrival order. -/
def L {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Fin n → Bool) : List (Fin n) :=
  ((List.finRange n).map σ).filter X

lemma foldl_filter {α β : Type*} (f : β → α → β) (p : α → Bool)
    (hf : ∀ s a, p a = false → f s a = s) :
    ∀ (l : List α) (s : β), l.foldl f s = (l.filter p).foldl f s
  | [], s => rfl
  | a :: l, s => by
    by_cases ha : p a = true
    · simp [List.filter_cons, ha, foldl_filter f p hf l]
    · have h' : p a = false := by simpa using ha
      simp [List.filter_cons, h', hf s a h', foldl_filter f p hf l]

lemma run_eq {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) (X Y : Fin n → Bool) (Q : Bool) :
    run k σ X Y Q = ((L σ X).foldl (step k X Y Q) (∅, false)).1 := by
  unfold run L
  rw [← foldl_filter (step k X Y Q) X (fun s a ha => by simp [step, ha]), List.foldl_map]

lemma L_nodup {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Fin n → Bool) : (L σ X).Nodup :=
  ((List.nodup_finRange n).map σ.injective).filter _

lemma mem_L {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Fin n → Bool) (a : Fin n) :
    a ∈ L σ X ↔ X a = true := by
  unfold L
  simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨σ.symm a, by simp⟩, h⟩

lemma fold_low {n : ℕ} (k : ℕ) (X Y : Fin n → Bool) (Q fl : Bool) :
    ∀ (l : List (Fin n)) (S : Finset (Fin n)), (∀ a ∈ l, X a = true) → l.Nodup →
      (∀ a ∈ l, a ∉ S) → S.card + l.length ≤ k - 1 →
      l.foldl (step k X Y Q) (S, fl) = (S ∪ l.toFinset, fl)
  | [], S, _, _, _, _ => by simp
  | a :: l, S, hX, hnd, hS, hc => by
    have ha : X a = true := hX a (by simp)
    have haS : a ∉ S := hS a (by simp)
    simp only [List.length_cons] at hc
    have hlt : S.card < k - 1 := by omega
    have hstep : step k X Y Q (S, fl) a = (insert a S, fl) := by
      simp [step, ha, hlt]
    rw [List.foldl_cons, hstep]
    rw [List.nodup_cons] at hnd
    rw [fold_low k X Y Q fl l (insert a S) (fun b hb => hX b (by simp [hb])) hnd.2
      (fun b hb => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hnd.1 (h ▸ hb), hS b (by simp [hb])⟩)
      (by rw [Finset.card_insert_of_notMem haS]; omega)]
    congr 1
    ext b; simp [or_assoc, or_left_comm]

lemma fold_full {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (X Y : Fin n → Bool) (Q fl : Bool) :
    ∀ (l : List (Fin n)) (S : Finset (Fin n)), S.card = k →
      l.foldl (step k X Y Q) (S, fl) = (S, fl)
  | [], S, _ => rfl
  | a :: l, S, hc => by
    have hstep : step k X Y Q (S, fl) a = (S, fl) := by
      unfold step
      have h1 : ¬ S.card < k - 1 := by omega
      have h2 : ¬ S.card = k - 1 := by omega
      simp [h1, h2]
    rw [List.foldl_cons, hstep, fold_full k hk X Y Q fl l S hc]

lemma mem_run_iff {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (X Y : Fin n → Bool) (Q : Bool)
    (l : List (Fin n)) (hX : ∀ a ∈ l, X a = true) (hnd : l.Nodup) (i : Fin n) :
    i ∈ (l.foldl (step k X Y Q) (∅, false)).1 ↔
      (∃ r < k - 1, l[r]? = some i) ∨ (l[k - 1]? = some i ∧ (Y i = false ∨ Q = true)) ∨
      (l[k]? = some i ∧ ∃ j, l[k - 1]? = some j ∧ Y j = true ∧ Q = false) := by
  have hsplit := List.take_append_drop (k - 1) l
  have hndsplit : (l.take (k - 1) ++ l.drop (k - 1)).Nodup := by rw [hsplit]; exact hnd
  rw [List.nodup_append] at hndsplit
  obtain ⟨hnd1, hnd2, hdisj⟩ := hndsplit
  have htlen : (l.take (k - 1)).length ≤ k - 1 := by simp
  have hfold1 := fold_low k X Y Q false (l.take (k - 1)) ∅
    (fun a ha => hX a (List.mem_of_mem_take ha)) hnd1 (by simp) (by simpa using htlen)
  rw [← hsplit, List.foldl_append, hfold1, Finset.empty_union]
  have hmem_take : i ∈ (l.take (k - 1)).toFinset ↔ ∃ r < k - 1, l[r]? = some i := by
    rw [List.mem_toFinset, List.mem_iff_getElem?]
    simp only [List.getElem?_take]
    constructor
    · rintro ⟨r, hr⟩
      by_cases h : r < k - 1
      · rw [if_pos h] at hr; exact ⟨r, h, hr⟩
      · rw [if_neg h] at hr; simp at hr
    · rintro ⟨r, h, hr⟩; exact ⟨r, by rw [if_pos h]; exact hr⟩
  rw [List.take_append_drop]
  rcases hd : l.drop (k - 1) with _ | ⟨e, rest⟩
  · -- fewer than k actives
    have hlen : l.length ≤ k - 1 := by
      have := congrArg List.length hd; simp at this; omega
    have h1 : l[k - 1]? = none := List.getElem?_eq_none (by omega)
    have h2 : l[k]? = none := List.getElem?_eq_none (by omega)
    simp only [List.foldl_nil, hmem_take, h1, h2, reduceCtorEq, false_and, or_false]
  · have hlen : k - 1 < l.length := by
      by_contra h
      have : l.drop (k - 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [this] at hd; simp at hd
    have htake_len : (l.take (k - 1)).length = k - 1 := by simp; omega
    have hcard : (l.take (k - 1)).toFinset.card = k - 1 := by
      rw [List.toFinset_card_of_nodup hnd1, htake_len]
    have he : l[k - 1]? = some e := by
      have := congrArg (fun m : List (Fin n) => m[0]?) hd
      simpa [List.getElem?_drop] using this
    have hf : l[k]? = rest[0]? := by
      have := congrArg (fun m : List (Fin n) => m[1]?) hd
      simp only [List.getElem?_drop] at this
      rw [Nat.sub_add_cancel hk] at this
      simpa using this
    have hmemd : ∀ b, b ∈ e :: rest → b ∈ l.drop (k - 1) := fun b hb => by rw [hd]; exact hb
    have hXe : X e = true := hX e (List.mem_of_mem_drop (hmemd e (by simp)))
    have heT : e ∉ (l.take (k - 1)).toFinset := by
      rw [List.mem_toFinset]; intro h; exact hdisj _ h _ (hmemd e (by simp)) rfl
    have hstep_lt : ¬ (l.take (k - 1)).toFinset.card < k - 1 := by omega
    have hcard_ins : (insert e (l.take (k - 1)).toFinset).card = k := by
      rw [Finset.card_insert_of_notMem heT, hcard]; exact Nat.sub_add_cancel hk
    rw [he, hf]
    rw [List.foldl_cons]
    cases hYe : Y e <;> cases hQ : Q
    · -- Y e = false
      have hs : step k X Y false ((l.take (k - 1)).toFinset, false) e =
          (insert e (l.take (k - 1)).toFinset, false) := by
        simp [step, hXe, hstep_lt, hcard, hYe]
      rw [hs, fold_full k hk X Y false false rest _ hcard_ins, Finset.mem_insert, hmem_take]
      constructor
      · rintro (rfl | h)
        · exact Or.inr (Or.inl ⟨rfl, Or.inl hYe⟩)
        · exact Or.inl h
      · rintro (h | ⟨h1, _⟩ | ⟨_, j, hj, hYj, _⟩)
        · exact Or.inr h
        · exact Or.inl (Option.some_inj.mp h1).symm
        · cases Option.some_inj.mp hj; rw [hYe] at hYj; cases hYj
    · have hs : step k X Y true ((l.take (k - 1)).toFinset, false) e =
          (insert e (l.take (k - 1)).toFinset, false) := by
        simp [step, hXe, hstep_lt, hcard, hYe]
      rw [hs, fold_full k hk X Y true false rest _ hcard_ins, Finset.mem_insert, hmem_take]
      constructor
      · rintro (rfl | h)
        · exact Or.inr (Or.inl ⟨rfl, Or.inl hYe⟩)
        · exact Or.inl h
      · rintro (h | ⟨h1, _⟩ | ⟨_, j, hj, hYj, _⟩)
        · exact Or.inr h
        · exact Or.inl (Option.some_inj.mp h1).symm
        · cases Option.some_inj.mp hj; rw [hYe] at hYj; cases hYj
    · -- Y e = true, Q = false
      have hs : step k X Y false ((l.take (k - 1)).toFinset, false) e =
          ((l.take (k - 1)).toFinset, true) := by
        simp [step, hXe, hstep_lt, hcard, hYe]
      rw [hs]
      rcases rest with _ | ⟨f, rest'⟩
      · simp only [List.foldl_nil, hmem_take]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, _⟩)
          · exact h
          · cases Option.some_inj.mp h1; rw [hYe] at h2; simp at h2
          · simp at h1
      · have hfT : f ∉ (l.take (k - 1)).toFinset := by
          rw [List.mem_toFinset]; intro h; exact hdisj _ h _ (hmemd f (by simp)) rfl
        have hXf : X f = true := hX f (List.mem_of_mem_drop (hmemd f (by simp)))
        have hs2 : step k X Y false ((l.take (k - 1)).toFinset, true) f =
            (insert f (l.take (k - 1)).toFinset, true) := by
          simp [step, hXf, hstep_lt, hcard]
        have hcard_f : (insert f (l.take (k - 1)).toFinset).card = k := by
          rw [Finset.card_insert_of_notMem hfT, hcard]; exact Nat.sub_add_cancel hk
        rw [List.foldl_cons, hs2, fold_full k hk X Y false true rest' _ hcard_f,
          Finset.mem_insert, hmem_take]
        simp only [List.getElem?_cons_zero]
        constructor
        · rintro (rfl | h)
          · exact Or.inr (Or.inr ⟨rfl, e, rfl, hYe, by simp⟩)
          · exact Or.inl h
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, _⟩)
          · exact Or.inr h
          · cases Option.some_inj.mp h1; rw [hYe] at h2; simp at h2
          · exact Or.inl (Option.some_inj.mp h1).symm
    · have hs : step k X Y true ((l.take (k - 1)).toFinset, false) e =
          (insert e (l.take (k - 1)).toFinset, true) := by
        simp [step, hXe, hstep_lt, hcard, hYe]
      rw [hs, fold_full k hk X Y true true rest _ hcard_ins, Finset.mem_insert, hmem_take]
      constructor
      · rintro (rfl | h)
        · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
        · exact Or.inl h
      · rintro (h | ⟨h1, _⟩ | ⟨_, j, hj, hYj, h3⟩)
        · exact Or.inr h
        · exact Or.inl (Option.some_inj.mp h1).symm
        · cases h3

/-! ## Part 2: the acceptance indicator as a sum of index indicators -/

lemma idx_unique {α : Type*} {l : List α} (hnd : l.Nodup) {r r' : ℕ} {a : α}
    (h1 : l[r]? = some a) (h2 : l[r']? = some a) : r = r' := by
  obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp h1
  exact (List.getElem?_inj h hnd).mp (h1.trans h2.symm)

lemma sum_range_idx {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup) (m : ℕ) (a : α) :
    (∑ r ∈ Finset.range m, if l[r]? = some a then (1 : ℝ) else 0) =
      if ∃ r < m, l[r]? = some a then 1 else 0 := by
  by_cases h : ∃ r < m, l[r]? = some a
  · obtain ⟨r0, hr0, hl⟩ := h
    rw [if_pos ⟨r0, hr0, hl⟩, Finset.sum_eq_single r0]
    · rw [if_pos hl]
    · intro b _ hb
      rw [if_neg]; intro hb'; exact hb (idx_unique hnd hb' hl)
    · intro h; exact absurd (Finset.mem_range.mpr hr0) h
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [if_neg]; intro h'; exact h ⟨r, Finset.mem_range.mp hr, h'⟩

lemma sum_pair {n : ℕ} {l : List (Fin n)} (k : ℕ) (i : Fin n) (Y : Fin n → Bool) (Q : Bool) :
    (∑ j, (if l[k]? = some i ∧ l[k - 1]? = some j then (1 : ℝ) else 0) *
        (if Y j = true ∧ Q = false then 1 else 0)) =
      if l[k]? = some i ∧ ∃ j, l[k - 1]? = some j ∧ Y j = true ∧ Q = false then 1 else 0 := by
  rcases h : l[k - 1]? with _ | j0
  · simp
  · have e : ∀ j, (if l[k]? = some i ∧ some j0 = some j then (1 : ℝ) else 0) *
        (if Y j = true ∧ Q = false then 1 else 0) =
        if j0 = j then (if l[k]? = some i ∧ Y j0 = true ∧ Q = false then 1 else 0) else 0 := by
      intro j
      by_cases hj : j0 = j
      · subst hj; by_cases h1 : l[k]? = some i <;> by_cases h2 : Y j0 = true ∧ Q = false <;>
          simp_all
      · simp [hj]
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, j0, rfl, h2, h3⟩
    · rintro ⟨h1, j, hj, h2, h3⟩; cases Option.some_inj.mp hj; exact ⟨h1, h2, h3⟩

noncomputable def I {n : ℕ} (i : Fin n) (r : ℕ) (σ : Equiv.Perm (Fin n)) (X : Fin n → Bool) : ℝ :=
  if (L σ X)[r]? = some i then 1 else 0

noncomputable def J {n : ℕ} (k : ℕ) (i j : Fin n) (σ : Equiv.Perm (Fin n)) (X : Fin n → Bool) : ℝ :=
  if (L σ X)[k]? = some i ∧ (L σ X)[k - 1]? = some j then 1 else 0

lemma ind_eq {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n)) (X Y : Fin n → Bool)
    (Q : Bool) (i : Fin n) :
    (if i ∈ run k σ X Y Q then (1 : ℝ) else 0) =
      (∑ r ∈ Finset.range (k - 1), I i r σ X) +
      I i (k - 1) σ X * (if Y i = false ∨ Q = true then 1 else 0) +
      ∑ j, J k i j σ X * (if Y j = true ∧ Q = false then 1 else 0) := by
  have hnd := L_nodup σ X
  unfold I J
  rw [sum_range_idx hnd, sum_pair, run_eq]
  simp only [mem_run_iff k hk X Y Q _ (fun a ha => (mem_L σ X a).mp ha) hnd]
  set l := L σ X
  by_cases hA : ∃ r < k - 1, l[r]? = some i
  · have hB : ¬ l[k - 1]? = some i := by
      intro hB; obtain ⟨r, hr, hl⟩ := hA; have := idx_unique hnd hl hB; omega
    have hC : ¬ l[k]? = some i := by
      intro hC; obtain ⟨r, hr, hl⟩ := hA; have := idx_unique hnd hl hC; omega
    simp [hA, hB, hC]
  · by_cases hB : l[k - 1]? = some i
    · have hC : ¬ l[k]? = some i := by
        intro hC; have := idx_unique hnd hB hC; omega
      by_cases hD : Y i = false ∨ Q = true <;> simp [hA, hB, hC, hD]
    · by_cases hC : l[k]? = some i ∧ ∃ j, l[k - 1]? = some j ∧ Y j = true ∧ Q = false
      · simp only [hA, hB, hC, false_or, or_true, if_true, false_and, if_false]; ring
      · simp only [hA, hB, hC, false_or, if_false, false_and]; ring

/-! ## Part 3: helpers copied from the accepted sibling proofs -/


lemma AR_eq_one {k d : ℕ} (h : d + 1 ≤ k) : StaticProphetSec.AR k d = 1 := by
  unfold StaticProphetSec.AR
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have : (d : ℝ) + 1 ≤ k := by exact_mod_cast h
  exact min_eq_left ((one_le_div hd).mpr this)

lemma AR_eq_div {k d : ℕ} (h : k ≤ d + 1) :
    StaticProphetSec.AR k d = (k : ℝ) / ((d : ℝ) + 1) := by
  unfold StaticProphetSec.AR
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast h
  exact min_eq_right ((div_le_one hd).mpr this)

/-- Pointwise identity behind the first equality. -/
lemma pointwise1 (k d : ℕ) (hk : 1 ≤ k) (b : Bool) :
    (k : ℝ) * ((if b = true ∧ k ≤ d then 1 else 0) / ((d : ℝ) * ((d : ℝ) + 1))) =
      StaticProphetSec.AR k (d - (if b = true then 1 else 0)) - StaticProphetSec.AR k d := by
  cases b with
  | false => simp
  | true =>
    simp only [true_and, if_true]
    by_cases h : k ≤ d
    · rw [if_pos h, AR_eq_div (by omega : k ≤ d - 1 + 1), AR_eq_div (by omega : k ≤ d + 1)]
      have hd1 : 1 ≤ d := le_trans hk h
      have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd1]; simp
      rw [hc]
      have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have h0 : (d : ℝ) ≠ 0 := by linarith
      have h1 : (d : ℝ) + 1 ≠ 0 := by linarith
      have e : (d : ℝ) - 1 + 1 = d := by ring
      rw [e, div_sub_div _ _ h0 h1, mul_div_assoc', mul_one]
      congr 1; ring
    · rw [if_neg h, AR_eq_one (by omega : d - 1 + 1 ≤ k), AR_eq_one (by omega : d + 1 ≤ k)]
      simp

lemma activationE_smul {n : ℕ} (p : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    activationE p (fun X => c * f X) = c * activationE p f := by
  unfold activationE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  ring

lemma activationE_sub {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    activationE p (fun X => f X - g X) = activationE p f - activationE p g := by
  unfold activationE
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  ring

lemma activationE_sum {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n))
    (f : Fin n → (Fin n → Bool) → ℝ) :
    activationE p (fun X => ∑ j ∈ s, f j X) = ∑ j ∈ s, activationE p (f j) := by
  unfold activationE
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [Finset.mul_sum]

/-- Coordinate factor of the product weight. -/
noncomputable def cf {n : ℕ} (p : Fin n → ℝ) (X : Fin n → Bool) (m : Fin n) : ℝ :=
  if X m = true then p m else 1 - p m

lemma weight_prod {n : ℕ} (p : Fin n → ℝ) (X : Fin n → Bool) :
    activationWeight p X = ∏ m, cf p X m := by
  unfold activationWeight CommitteeVoting.SingleVoter.pbWeight cf
  rw [Finset.prod_ite]
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext m; simp

/-- Flip coordinate `j`. -/
def flip {n : ℕ} (j : Fin n) (X : Fin n → Bool) : Fin n → Bool :=
  Function.update X j (!X j)

lemma flip_flip {n : ℕ} (j : Fin n) (X : Fin n → Bool) : flip j (flip j X) = X := by
  unfold flip
  funext m
  by_cases h : m = j
  · subst h; simp
  · simp [Function.update_of_ne h]

def flipEquiv {n : ℕ} (j : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := flip j
  invFun := flip j
  left_inv := flip_flip j
  right_inv := flip_flip j

lemma flip_apply_self {n : ℕ} (j : Fin n) (X : Fin n → Bool) : flip j X j = !X j := by
  simp [flip]

lemma flip_apply_ne {n : ℕ} (j : Fin n) (X : Fin n → Bool) {m : Fin n} (h : m ≠ j) :
    flip j X m = X m := by
  simp [flip, Function.update_of_ne h]

/-- Rest-of-product, independent of coordinate `j`. -/
noncomputable def rest {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (X : Fin n → Bool) : ℝ :=
  ∏ m ∈ Finset.univ.erase j, cf p X m

lemma rest_flip {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (X : Fin n → Bool) :
    rest p j (flip j X) = rest p j X := by
  unfold rest
  refine Finset.prod_congr rfl (fun m hm => ?_)
  unfold cf
  rw [flip_apply_ne j X (Finset.ne_of_mem_erase hm)]

lemma weight_split {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (X : Fin n → Bool) :
    activationWeight p X = cf p X j * rest p j X := by
  rw [weight_prod, rest, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

/-- Key independence identity: if `g` does not depend on coordinate `j`, then
`p_j E[g] = E[1[X_j] g]`. -/
lemma indep {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ X, g (flip j X) = g X) :
    p j * activationE p g = activationE p (fun X => (if X j = true then 1 else 0) * g X) := by
  unfold activationE
  -- sums over X_j = false transfer to X_j = true via the flip
  have hswap : ∑ X : Fin n → Bool, (if X j = true then 0 else 1) * (rest p j X * g X) =
      ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [← (flipEquiv j).sum_comp]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    simp only [flipEquiv, Equiv.coe_fn_mk, rest_flip, hg, flip_apply_self]
    cases X j <;> simp
  have hL : ∑ X : Fin n → Bool, activationWeight p X * g X =
      ∑ X : Fin n → Bool, (if X j = true then p j else 0) * (rest p j X * g X) +
      ∑ X : Fin n → Bool, (if X j = true then 0 else 1 - p j) * (rest p j X * g X) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    rw [weight_split p j X]; unfold cf
    split_ifs <;> ring
  have hL2 : ∑ X : Fin n → Bool, (if X j = true then 0 else 1 - p j) * (rest p j X * g X) =
      (1 - p j) * ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [← hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    split_ifs <;> ring
  have hL1 : ∑ X : Fin n → Bool, (if X j = true then p j else 0) * (rest p j X * g X) =
      p j * ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    split_ifs <;> ring
  have hR : ∑ X : Fin n → Bool, activationWeight p X * ((if X j = true then 1 else 0) * g X) =
      p j * ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    rw [weight_split p j X]; unfold cf
    split_ifs <;> ring
  rw [hL, hL1, hL2, hR]
  ring

/-- `otherCount X i - [X_j]` counts active elements outside `{i, j}`. -/
lemma otherCount_sub {n : ℕ} (X : Fin n → Bool) {i j : Fin n} (hji : j ≠ i) :
    otherCount X i - (if X j = true then 1 else 0) =
      (((Finset.univ.erase i).erase j).filter (fun m => X m = true)).card := by
  unfold otherCount
  rw [Finset.filter_erase _ j (Finset.univ.erase i)]
  by_cases hj : X j = true
  · rw [if_pos hj]
    have hmem : j ∈ (Finset.univ.erase i).filter (fun m => X m = true) := by
      simp [hji, hj]
    rw [Finset.card_erase_of_mem hmem]
  · rw [if_neg hj]
    have : j ∉ (Finset.univ.erase i).filter (fun m => X m = true) := by simp [hj]
    rw [Finset.erase_eq_of_notMem this]
    simp


lemma G_flip {n : ℕ} (k : ℕ) (X : Fin n → Bool) {i j : Fin n} (hji : j ≠ i) :
    StaticProphetSec.AR k (otherCount (flip j X) i - (if flip j X j = true then 1 else 0)) =
      StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) := by
  rw [otherCount_sub _ hji, otherCount_sub _ hji]
  have e : ((Finset.univ.erase i).erase j).filter (fun m => flip j X m = true) =
      ((Finset.univ.erase i).erase j).filter (fun m => X m = true) := by
    refine Finset.filter_congr (fun m hm => ?_)
    rw [flip_apply_ne j X (Finset.ne_of_mem_erase hm)]
  rw [e]

lemma mul_AR_pred (k d : ℕ) :
    (d : ℝ) * StaticProphetSec.AR k (d - 1) = min (k : ℝ) (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp
  · unfold StaticProphetSec.AR
    have hc : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      rw [Nat.cast_sub h]; simp
    rw [hc, mul_min_of_nonneg _ _ (Nat.cast_nonneg d), min_comm, mul_one]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [mul_div_cancel₀ _ this]

lemma sum_pointwise {n : ℕ} (k : ℕ) (X : Fin n → Bool) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, (if X j = true then 1 else 0) *
      StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) =
      min (k : ℝ) (otherCount X i : ℝ) := by
  rw [← mul_AR_pred]
  have : ∀ j ∈ Finset.univ.erase i, (if X j = true then (1 : ℝ) else 0) *
      StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) =
      (if X j = true then (1 : ℝ) else 0) * StaticProphetSec.AR k (otherCount X i - 1) := by
    intro j _; by_cases h : X j = true <;> simp [h]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
  congr 1
  unfold otherCount
  rw [Finset.natCast_card_filter]


theorem fc (n k : ℕ) (hk : 1 ≤ k) (p : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ j, p j = (k : ℝ))
    (i : Fin n) (hi : 0 < p i) :
    (k : ℝ) * (∑ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
      (if X j = true ∧ k ≤ otherCount X i then 1 else 0) /
        ((otherCount X i : ℝ) * ((otherCount X i : ℝ) + 1)))) =
      (∑ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
        StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) -
          StaticProphetSec.AR k (otherCount X i))) ∧
    (∑ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
      StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) -
        StaticProphetSec.AR k (otherCount X i))) =
      activationE p (fun X => min (k : ℝ) (otherCount X i : ℝ)) -
        ((k : ℝ) - p i) * activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) := by
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_left_comm, ← activationE_smul]
    congr 2
    funext X
    exact pointwise1 k _ hk (X j)
  · have hS : ∑ j ∈ Finset.univ.erase i, p j = (k : ℝ) - p i := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hsum]
    have h1 : ∀ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
        StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) -
          StaticProphetSec.AR k (otherCount X i)) =
        activationE p (fun X => (if X j = true then 1 else 0) *
          StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0))) -
        p j * activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) := by
      intro j hj
      rw [activationE_sub, mul_sub, indep p j _ (fun X => G_flip k X (Finset.ne_of_mem_erase hj))]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hS,
      ← activationE_sum]
    congr 2
    funext X
    exact sum_pointwise k X i



/-- Pointwise identity: `AR_k(d) = [d ≤ k-2] + k·[k-1 ≤ d]/(d+1)`. -/
lemma AR_split (k d : ℕ) (hk : 1 ≤ k) :
    StaticProphetSec.AR k d =
      (if (d : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) +
      (k : ℝ) * (if k - 1 ≤ d then 1 / ((d : ℝ) + 1) else 0) := by
  unfold StaticProphetSec.AR
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  by_cases h : (d : ℤ) ≤ (k : ℤ) - 2
  · have h2 : ¬ (k - 1 ≤ d) := by omega
    rw [if_pos h, if_neg h2]
    have : (d : ℝ) + 1 ≤ k := by
      have : d + 1 ≤ k := by omega
      exact_mod_cast this
    rw [min_eq_left ((one_le_div hd).mpr this)]
    ring
  · have h2 : k - 1 ≤ d := by omega
    rw [if_neg h, if_pos h2]
    have : (k : ℝ) ≤ (d : ℝ) + 1 := by
      have : k ≤ d + 1 := by omega
      exact_mod_cast this
    rw [min_eq_right ((div_le_one hd).mpr this)]
    field_simp
    ring

lemma activationE_add_smul {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) (c : ℝ) :
    activationE p (fun X => f X + c * g X) = activationE p f + c * activationE p g := by
  unfold activationE
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  ring


theorem sc (n k : ℕ) (hk : 1 ≤ k) (p : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ j, p j = (k : ℝ))
    (i : Fin n) (hi : 0 < p i) :
    activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) =
      activationE p (fun X => if (otherCount X i : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) +
      (k : ℝ) * activationE p (fun X => if k - 1 ≤ otherCount X i then
        1 / ((otherCount X i : ℝ) + 1) else 0) ∧
    (k : ℝ) * activationE p (fun X => if k - 1 ≤ otherCount X i then
      1 / ((otherCount X i : ℝ) + 1) else 0) =
      activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) -
      activationE p (fun X => if (otherCount X i : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) := by
  have h1 : activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) =
      activationE p (fun X => if (otherCount X i : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) +
      (k : ℝ) * activationE p (fun X => if k - 1 ≤ otherCount X i then
        1 / ((otherCount X i : ℝ) + 1) else 0) := by
    rw [← activationE_add_smul]
    congr 1
    funext X
    exact AR_split k _ hk
  exact ⟨h1, by rw [h1]; ring⟩

/-! ## Part 4: averaging over Y and Q -/

lemma sumW {n : ℕ} (p : Fin n → ℝ) : ∑ Y : Fin n → Bool, activationWeight p Y = 1 := by
  simp only [weight_prod, cf]
  rw [← Fintype.prod_sum (fun m (b : Bool) => if b = true then p m else 1 - p m)]
  simp

lemma activationE_one {n : ℕ} (p : Fin n → ℝ) : activationE p (fun _ => 1) = 1 := by
  unfold activationE; simp [sumW]

lemma margW {n : ℕ} (p : Fin n → ℝ) (j : Fin n) :
    ∑ Y : Fin n → Bool, activationWeight p Y * (if Y j = true then 1 else 0) = p j := by
  have := indep p j (fun _ => 1) (fun _ => rfl)
  rw [activationE_one, mul_one] at this
  rw [this]; unfold activationE; simp

noncomputable def cw (k : ℕ) (Q : Bool) : ℝ := if Q = true then coinBias k else 1 - coinBias k

lemma sumYQ {n : ℕ} (k : ℕ) (p : Fin n → ℝ) (i : Fin n) (A B : ℝ) (C : Fin n → ℝ) :
    ∑ Y : Fin n → Bool, ∑ Q : Bool, activationWeight p Y * cw k Q *
      (A + B * (if Y i = false ∨ Q = true then 1 else 0) +
        ∑ j, C j * (if Y j = true ∧ Q = false then 1 else 0)) =
      A + B * (1 - p i * (1 - coinBias k)) + ∑ j, C j * (p j * (1 - coinBias k)) := by
  set c := coinBias k
  have inner : ∀ Y : Fin n → Bool, ∑ Q : Bool, activationWeight p Y * cw k Q *
      (A + B * (if Y i = false ∨ Q = true then 1 else 0) +
        ∑ j, C j * (if Y j = true ∧ Q = false then 1 else 0)) =
      activationWeight p Y * (A + B) +
      (-(1 - c) * B) * (activationWeight p Y * (if Y i = true then 1 else 0)) +
      ∑ j, ((1 - c) * C j) * (activationWeight p Y * (if Y j = true then 1 else 0)) := by
    intro Y
    rw [Fintype.sum_bool]
    simp only [cw, if_true, Bool.false_eq_true, if_false, or_true, and_false, mul_zero,
      Finset.sum_const_zero, add_zero, or_false, and_true]
    have e1 : ∑ j, C j * (if Y j = true then (1 : ℝ) else 0) * (1 - c) =
        ∑ j, (1 - c) * C j * (if Y j = true then 1 else 0) := by
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have e2 : ∑ j, (1 - c) * C j * (activationWeight p Y * (if Y j = true then (1 : ℝ) else 0)) =
        activationWeight p Y * ∑ j, (1 - c) * C j * (if Y j = true then 1 else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    have hz : ∑ j, C j * (if Y j = true ∧ true = false then (1 : ℝ) else 0) = 0 := by simp
    rw [hz, e2, ← e1, ← Finset.sum_mul]
    generalize (∑ x, C x * if Y x = true then (1 : ℝ) else 0) = S
    cases hY : Y i <;> simp <;> ring
  rw [Finset.sum_congr rfl (fun Y _ => inner Y), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, sumW, ← Finset.mul_sum, margW, Finset.sum_comm]
  simp only [← Finset.mul_sum, margW]
  rw [one_mul]
  have : ∑ j, (1 - c) * C j * p j = ∑ j, C j * (p j * (1 - c)) :=
    Finset.sum_congr rfl (fun j _ => by ring)
  rw [this]; ring

/-! ## Part 5: counting permutations by symmetry -/

lemma L_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Fin n → Bool) {a b : Fin n}
    (hab : X a = X b) : L (Equiv.swap a b * σ) X = (L σ X).map (Equiv.swap a b) := by
  unfold L
  have hX : X ∘ (Equiv.swap a b) = X := by
    funext t
    simp only [Function.comp]
    rcases eq_or_ne t a with rfl | hta
    · simp [hab]
    · rcases eq_or_ne t b with rfl | htb
      · simp [hab]
      · rw [Equiv.swap_apply_of_ne_of_ne hta htb]
  rw [Equiv.Perm.coe_mul, ← List.map_map, List.filter_map, hX]

lemma L_length {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Fin n → Bool) :
    (L σ X).length = (Finset.univ.filter (fun j => X j = true)).card := by
  rw [← List.toFinset_card_of_nodup (L_nodup σ X)]
  congr 1; ext a; simp [mem_L]

lemma sum_perm_mulLeft {n : ℕ} (τ : Equiv.Perm (Fin n)) (F : Equiv.Perm (Fin n) → ℝ) :
    ∑ σ, F (τ * σ) = ∑ σ, F σ :=
  Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

lemma sum_perm_one {n : ℕ} : ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) = (n.factorial : ℝ) := by
  simp [Fintype.card_perm]

/-- Number of arrival orders in which `a` is the `r`-th active element. -/
noncomputable def N {n : ℕ} (X : Fin n → Bool) (r : ℕ) (a : Fin n) : ℝ :=
  ∑ σ, if (L σ X)[r]? = some a then (1 : ℝ) else 0

lemma N_symm {n : ℕ} (X : Fin n → Bool) (r : ℕ) {a b : Fin n} (hab : X a = X b) :
    N X r a = N X r b := by
  unfold N
  rw [← sum_perm_mulLeft (Equiv.swap a b)]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [L_swap σ X hab, List.getElem?_map]
  congr 1
  apply propext
  constructor
  · intro h
    obtain ⟨c, hc, hca⟩ := Option.map_eq_some_iff.mp h
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hca
    rw [hc, hca]
  · intro h; rw [h]; simp

lemma map_swap_eq_some {n : ℕ} (a b x : Fin n) (o : Option (Fin n)) :
    Option.map (Equiv.swap a b) o = some x ↔ o = some (Equiv.swap a b x) := by
  constructor
  · intro h
    obtain ⟨c, hc, hca⟩ := Option.map_eq_some_iff.mp h
    rw [Equiv.swap_apply_eq_iff] at hca
    rw [hc, hca]
  · intro h; rw [h]; simp

lemma card_active {n : ℕ} (X : Fin n → Bool) (i : Fin n) (hXi : X i = true) :
    (Finset.univ.filter (fun j => X j = true)).card = otherCount X i + 1 := by
  have hmem : i ∈ Finset.univ.filter (fun j => X j = true) := by simp [hXi]
  rw [← Finset.card_erase_add_one hmem, ← Finset.filter_erase]
  rfl

lemma N_total {n : ℕ} (X : Fin n → Bool) (r : ℕ) :
    ∑ a ∈ Finset.univ.filter (fun j => X j = true), N X r a =
      if r < (Finset.univ.filter (fun j => X j = true)).card then (n.factorial : ℝ) else 0 := by
  unfold N
  rw [Finset.sum_comm]
  have h : ∀ σ : Equiv.Perm (Fin n),
      (∑ a ∈ Finset.univ.filter (fun j => X j = true),
        if (L σ X)[r]? = some a then (1 : ℝ) else 0) =
      if r < (Finset.univ.filter (fun j => X j = true)).card then 1 else 0 := by
    intro σ
    rw [← L_length σ X]
    rcases hc : (L σ X)[r]? with _ | c
    · have : ¬ r < (L σ X).length := by
        rw [List.getElem?_eq_none_iff] at hc; omega
      simp [this]
    · have hlt : r < (L σ X).length := (List.getElem?_eq_some_iff.mp hc).1
      have hcm : c ∈ Finset.univ.filter (fun j => X j = true) := by
        have : c ∈ L σ X := List.mem_iff_getElem?.mpr ⟨r, hc⟩
        simpa [mem_L] using this
      simp only [Option.some_inj, if_pos hlt]
      rw [Finset.sum_ite_eq]; simp [hcm]
  rw [Finset.sum_congr rfl (fun σ _ => h σ)]
  split_ifs <;> simp [Fintype.card_perm]

lemma N_val {n : ℕ} (X : Fin n → Bool) (r : ℕ) (i : Fin n) (hXi : X i = true) :
    N X r i = (if r < otherCount X i + 1 then (n.factorial : ℝ) else 0) /
      ((otherCount X i : ℝ) + 1) := by
  have ht := N_total X r
  rw [Finset.sum_congr rfl (fun a ha => N_symm X r (b := i)
    (by rw [hXi]; exact (Finset.mem_filter.mp ha).2)), Finset.sum_const,
    card_active X i hXi, nsmul_eq_mul] at ht
  rw [← ht]; push_cast
  field_simp

noncomputable def N2 {n : ℕ} (X : Fin n → Bool) (k : ℕ) (i j : Fin n) : ℝ :=
  ∑ σ, J k i j σ X

lemma N2_symm {n : ℕ} (X : Fin n → Bool) (k : ℕ) {i j j' : Fin n} (hj : j ≠ i) (hj' : j' ≠ i)
    (hX : X j = X j') : N2 X k i j = N2 X k i j' := by
  unfold N2 J
  rw [← sum_perm_mulLeft (Equiv.swap j j')]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [L_swap σ X hX, List.getElem?_map, map_swap_eq_some,
    Equiv.swap_apply_of_ne_of_ne hj.symm hj'.symm, Equiv.swap_apply_left]

lemma J_sum {n : ℕ} (X : Fin n → Bool) (k : ℕ) (hk : 1 ≤ k) (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    ∑ j ∈ (Finset.univ.erase i).filter (fun j => X j = true), J k i j σ X = I i k σ X := by
  unfold J I
  have hnd := L_nodup σ X
  by_cases hC : (L σ X)[k]? = some i
  · have hlt : k < (L σ X).length := (List.getElem?_eq_some_iff.mp hC).1
    have he : (L σ X)[k - 1]? = some (L σ X)[k - 1] := List.getElem?_eq_getElem (by omega)
    set e := (L σ X)[k - 1]
    have hei : e ≠ i := by
      intro h; rw [h] at he; have := idx_unique hnd he hC; omega
    have hem : e ∈ (Finset.univ.erase i).filter (fun j => X j = true) := by
      have : e ∈ L σ X := List.getElem_mem _
      simp [hei, (mem_L σ X e).mp this]
    simp only [hC, he, true_and, Option.some_inj, if_true]
    rw [Finset.sum_ite_eq]; simp [hem]
  · simp [hC]

lemma N2_zero_inactive {n : ℕ} (X : Fin n → Bool) (k : ℕ) (i j : Fin n) (hj : X j = false) :
    N2 X k i j = 0 := by
  unfold N2 J
  refine Finset.sum_eq_zero (fun σ _ => ?_)
  rw [if_neg]
  rintro ⟨_, h⟩
  have : j ∈ L σ X := List.mem_iff_getElem?.mpr ⟨_, h⟩
  rw [mem_L] at this; rw [this] at hj; cases hj

lemma N2_zero_self {n : ℕ} (X : Fin n → Bool) (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    N2 X k i i = 0 := by
  unfold N2 J
  refine Finset.sum_eq_zero (fun σ _ => ?_)
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have := idx_unique (L_nodup σ X) h1 h2; omega

lemma N2_val {n : ℕ} (X : Fin n → Bool) (k : ℕ) (hk : 1 ≤ k) (i j : Fin n) (hji : j ≠ i)
    (hXj : X j = true) : N2 X k i j = N X k i / (otherCount X i : ℝ) := by
  have ht : ∑ j' ∈ (Finset.univ.erase i).filter (fun j => X j = true), N2 X k i j' = N X k i := by
    unfold N2 N
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [J_sum X k hk i σ]; rfl
  rw [Finset.sum_congr rfl (fun j' hj' => N2_symm X k (j := j') (j' := j)
    (Finset.ne_of_mem_erase (Finset.mem_filter.mp hj').1) hji
    (by rw [hXj]; exact (Finset.mem_filter.mp hj').2)), Finset.sum_const, nsmul_eq_mul] at ht
  have hpos : (0 : ℝ) < otherCount X i := by
    have : 0 < otherCount X i := Finset.card_pos.mpr ⟨j, by simp [hji, hXj]⟩
    exact_mod_cast this
  rw [← ht]
  unfold otherCount at hpos ⊢
  field_simp

/-! ## Part 6: the conditional acceptance probability for a fixed activation vector -/

noncomputable def gX {n : ℕ} (k : ℕ) (p : Fin n → ℝ) (i : Fin n) (X : Fin n → Bool) : ℝ :=
  StaticProphetSec.AR k (otherCount X i) -
    ((k : ℝ) * p i / (2 * (k : ℝ) + 1)) *
      (if k - 1 ≤ otherCount X i then 1 / ((otherCount X i : ℝ) + 1) else 0) +
    ((k : ℝ) / (2 * (k : ℝ) + 1)) *
      ∑ j ∈ Finset.univ.erase i, p j *
        ((if X j = true ∧ k ≤ otherCount X i then 1 else 0) /
          ((otherCount X i : ℝ) * ((otherCount X i : ℝ) + 1)))

lemma sum_min (k m : ℕ) :
    (∑ r ∈ Finset.range k, if r < m then (1 : ℝ) else 0) = (min k m : ℕ) := by
  rw [Finset.sum_boole]
  congr 1
  have : (Finset.range k).filter (fun r => r < m) = Finset.range (min k m) := by
    ext r; simp [lt_min_iff]
  rw [this, Finset.card_range]

lemma AR_pieces (k s : ℕ) (hk : 1 ≤ k) :
    ((min (k - 1) (s + 1) : ℕ) : ℝ) / ((s : ℝ) + 1) +
      (if k - 1 < s + 1 then 1 else 0) / ((s : ℝ) + 1) = StaticProphetSec.AR k s := by
  have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  by_cases h : k - 1 < s + 1
  · rw [AR_eq_div (by omega), if_pos h, min_eq_left (by omega), ← add_div]
    congr 1
    rw [Nat.cast_sub hk]; push_cast; ring
  · rw [AR_eq_one (by omega), if_neg h, min_eq_right (by omega)]
    push_cast; simp [hs.ne']

lemma perX {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (p : Fin n → ℝ) (i : Fin n) (X : Fin n → Bool)
    (hXi : X i = true) :
    ∑ Y : Fin n → Bool, ∑ Q : Bool, ∑ σ : Equiv.Perm (Fin n),
      activationWeight p Y * cw k Q / (n.factorial : ℝ) *
        (if i ∈ run k σ X Y Q then 1 else 0) = gX k p i X := by
  have e1 : ∑ Y : Fin n → Bool, ∑ Q : Bool, ∑ σ : Equiv.Perm (Fin n),
      activationWeight p Y * cw k Q / (n.factorial : ℝ) * (if i ∈ run k σ X Y Q then 1 else 0) =
      ∑ σ : Equiv.Perm (Fin n), (1 / (n.factorial : ℝ)) *
        ((∑ r ∈ Finset.range (k - 1), I i r σ X) +
        I i (k - 1) σ X * (1 - p i * (1 - coinBias k)) +
        ∑ j, J k i j σ X * (p j * (1 - coinBias k))) := by
    rw [Finset.sum_congr rfl (fun Y _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [← sumYQ k p i, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [ind_eq k hk σ X Y Q i]; ring
  rw [e1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm,
    ← Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [← Finset.sum_mul]
  have hI : ∀ r, ∑ σ : Equiv.Perm (Fin n), I i r σ X = N X r i := fun r => rfl
  have hJ : ∀ j, ∑ σ : Equiv.Perm (Fin n), J k i j σ X = N2 X k i j := fun j => rfl
  simp only [hI, hJ]
  -- the j-sum
  have hJsum : ∑ j, N2 X k i j * (p j * (1 - coinBias k)) =
      ∑ j ∈ Finset.univ.erase i, (if X j = true then 1 else 0) *
        (N X k i / (otherCount X i : ℝ)) * (p j * (1 - coinBias k)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), N2_zero_self X k hk i, zero_mul, zero_add]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hji := Finset.ne_of_mem_erase hj
    cases hXj : X j
    · rw [N2_zero_inactive X k i j hXj]; simp
    · rw [N2_val X k hk i j hji hXj]; simp
  rw [hJsum]
  have hRsum : ∑ r ∈ Finset.range (k - 1), N X r i =
      (n.factorial : ℝ) * ((min (k - 1) (otherCount X i + 1) : ℕ) : ℝ) /
        ((otherCount X i : ℝ) + 1) := by
    simp only [N_val X _ i hXi]
    rw [← Finset.sum_div, ← sum_min, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    split_ifs <;> simp
  rw [hRsum, N_val X _ i hXi, N_val X _ i hXi]
  have hc : 1 - coinBias k = (k : ℝ) / (2 * (k : ℝ) + 1) := by
    simp only [coinBias]
    have : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    field_simp; ring
  rw [hc]
  unfold gX
  rw [← AR_pieces k (otherCount X i) hk]
  have hF : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  generalize (n.factorial : ℝ) = F at *
  generalize otherCount X i = s at *
  have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hk0 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  -- termwise comparison of the j-sums
  have hj : ∀ j ∈ Finset.univ.erase i,
      (if X j = true then 1 else 0) * ((if k < s + 1 then F else 0) / ((s : ℝ) + 1) / (s : ℝ)) *
        (p j * ((k : ℝ) / (2 * (k : ℝ) + 1))) =
      F * (p j * ((if X j = true ∧ k ≤ s then 1 else 0) / ((s : ℝ) * ((s : ℝ) + 1))) *
        ((k : ℝ) / (2 * (k : ℝ) + 1))) := by
    intro j _
    by_cases h1 : X j = true <;> by_cases h2 : k ≤ s
    · rw [if_pos h1, if_pos (by omega), if_pos ⟨h1, h2⟩]
      have : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      field_simp
    · rw [if_neg (show ¬ k < s + 1 by omega)]; simp [h2]
    · simp [h1]
    · simp [h1]
  rw [Finset.sum_congr rfl hj, ← Finset.mul_sum, ← Finset.sum_mul]
  by_cases h : k - 1 < s + 1
  · rw [if_pos h, if_pos h, if_pos (show k - 1 ≤ s by omega)]
    field_simp
    ring
  · rw [if_neg h, if_neg h, if_neg (show ¬ k - 1 ≤ s by omega)]
    field_simp
    ring

/-! ## Part 7: averaging over X -/

lemma otherCount_flip_self {n : ℕ} (X : Fin n → Bool) (i : Fin n) :
    otherCount (flip i X) i = otherCount X i := by
  unfold otherCount
  congr 1
  refine Finset.filter_congr (fun m hm => ?_)
  rw [flip_apply_ne i X (Finset.ne_of_mem_erase hm)]

lemma gX_flip {n : ℕ} (k : ℕ) (p : Fin n → ℝ) (i : Fin n) (X : Fin n → Bool) :
    gX k p i (flip i X) = gX k p i X := by
  unfold gX
  rw [otherCount_flip_self]
  congr 2
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [flip_apply_ne i X (Finset.ne_of_mem_erase hj)]

lemma condAcc_eq {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (p : Fin n → ℝ) (i : Fin n) (hi : p i ≠ 0) :
    conditionalAcceptance k p i = activationE p (gX k p i) := by
  unfold conditionalAcceptance
  have hsum : ∑ ω : Outcome n, weight k p ω *
      (if i ∈ run k ω.2.2.2 ω.1 ω.2.1 ω.2.2.1 ∧ ω.1 i = true then 1 else 0) =
      activationE p (fun X => (if X i = true then 1 else 0) * gX k p i X) := by
    simp only [Outcome, Fintype.sum_prod_type]
    unfold activationE
    refine Finset.sum_congr rfl (fun X _ => ?_)
    by_cases hXi : X i = true
    · show _ = activationWeight p X * ((if X i = true then 1 else 0) * gX k p i X)
      rw [← perX k hk p i X hXi, if_pos hXi, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Y _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp only [weight, cw, hXi, and_true]
      ring
    · have hXf : X i = false := by simpa using hXi
      simp [hXf]
  rw [hsum, ← indep p i _ (fun X => gX_flip k p i X)]
  field_simp

/-! ## Part 8: the Poisson-binomial expectation and the inequality -/

def boolEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun X := Finset.univ.filter (fun j => X j = true)
  invFun A := fun j => decide (j ∈ A)
  left_inv X := by funext j; simp
  right_inv A := by ext j; simp

lemma pbE_eq {n : ℕ} (f : ℕ → ℝ) (p : Fin n → ℝ) :
    StaticProphetSec.pbE f p = activationE p (fun X => f (activeCount X)) := by
  unfold StaticProphetSec.pbE CommitteeVoting.SingleVoter.pbPMF
  have e1 : ∑ ℓ ∈ Finset.range (n + 1), f ℓ *
      ∑ A ∈ Finset.powersetCard ℓ Finset.univ, CommitteeVoting.SingleVoter.pbWeight p Finset.univ A =
      ∑ ℓ ∈ Finset.range (n + 1), ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset with A.card = ℓ,
        f A.card * CommitteeVoting.SingleVoter.pbWeight p Finset.univ A := by
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [Finset.mul_sum, Finset.powersetCard_eq_filter]
    refine Finset.sum_congr rfl (fun A hA => ?_)
    rw [(Finset.mem_filter.mp hA).2]
  rw [e1, Finset.sum_fiberwise_of_maps_to (fun A _ => by
    simp only [Finset.mem_range]
    have := Finset.card_le_univ A
    simp at this; omega), Finset.powerset_univ]
  unfold activationE activationWeight activeCount
  exact (Fintype.sum_equiv (boolEquiv n) _ _ (fun X => by simp [boolEquiv]; ring)).symm

lemma activeCount_split {n : ℕ} (X : Fin n → Bool) (i : Fin n) :
    activeCount X = otherCount X i + (if X i = true then 1 else 0) := by
  by_cases hXi : X i = true
  · rw [if_pos hXi]; exact card_active X i hXi
  · rw [if_neg hXi, add_zero]
    unfold activeCount otherCount
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [hXi])]

lemma weight_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → Bool) : 0 ≤ activationWeight p X := by
  rw [weight_prod]
  refine Finset.prod_nonneg (fun m _ => ?_)
  unfold cf
  have := hp m
  split_ifs
  · exact this.1
  · linarith [this.2]

lemma activationE_mono {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (f g : (Fin n → Bool) → ℝ) (hfg : ∀ X, f X ≤ g X) : activationE p f ≤ activationE p g := by
  unfold activationE
  exact Finset.sum_le_sum (fun X _ => mul_le_mul_of_nonneg_left (hfg X) (weight_nonneg p hp X))

lemma h_diff (k s : ℕ) (hk : 1 ≤ k) :
    h k (s + 1) - h k s ≤ (if (s : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) / (2 * (k : ℝ) + 1) := by
  unfold h
  have hD : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hD.le
  push_cast
  by_cases h1 : s + 2 ≤ k
  · rw [AR_eq_one (k := k) (d := s + 1) (by omega), AR_eq_one (k := k) (d := s) (by omega),
      if_pos (by omega),
      min_eq_right (by exact_mod_cast (show s + 1 ≤ k by omega)),
      min_eq_right (by exact_mod_cast (show s ≤ k by omega))]
    linarith
  · rw [if_neg (by omega)]
    by_cases h2 : s + 1 = k
    · rw [AR_eq_one (k := k) (d := s) (by omega), AR_eq_div (k := k) (d := s + 1) (by omega),
        min_eq_left (by exact_mod_cast (show k ≤ s + 1 by omega)),
        min_eq_right (by exact_mod_cast (show s ≤ k by omega))]
      have hk' : (k : ℝ) = (s : ℝ) + 1 := by exact_mod_cast h2.symm
      rw [hk']; push_cast
      field_simp
      ring_nf; rfl
    · rw [AR_eq_div (k := k) (d := s + 1) (by omega), AR_eq_div (k := k) (d := s) (by omega),
        min_eq_left (by exact_mod_cast (show k ≤ s + 1 by omega)),
        min_eq_left (by exact_mod_cast (show k ≤ s by omega))]
      push_cast
      have h3 : (k : ℝ) / ((s : ℝ) + 1 + 1) ≤ (k : ℝ) / ((s : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      nlinarith

end Sol_SCRS_count_inclusion

open SampleCRS.AlmostGreedy in
theorem solution (n k : ℕ) (hk : 1 ≤ k) (p : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ j, p j = (k : ℝ))
    (i : Fin n) (hi : 0 < p i) :
    StaticProphetSec.pbE (h k) p =
      activationE p (fun X => h k (otherCount X i)) + p i *
        activationE p (fun X => h k (otherCount X i + 1) - h k (otherCount X i)) ∧
    activationE p (fun X => h k (otherCount X i)) + p i *
      activationE p (fun X => h k (otherCount X i + 1) - h k (otherCount X i)) ≤
      activationE p (fun X => h k (otherCount X i)) + p i / (2 * (k : ℝ) + 1) *
        activationE p (fun X => if (otherCount X i : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) ∧
    activationE p (fun X => h k (otherCount X i)) + p i / (2 * (k : ℝ) + 1) *
      activationE p (fun X => if (otherCount X i : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) =
      conditionalAcceptance k p i := by
  open Sol_SCRS_count_inclusion in
  refine ⟨?_, ?_, ?_⟩
  · -- (a)
    rw [pbE_eq, indep p i _ (fun X => by rw [otherCount_flip_self])]
    unfold activationE
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    simp only [activeCount_split X i]
    by_cases hXi : X i = true <;> simp [hXi] <;> ring
  · -- (b)
    have hD : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have : p i * activationE p (fun X => h k (otherCount X i + 1) - h k (otherCount X i)) ≤
        p i / (2 * (k : ℝ) + 1) *
          activationE p (fun X => if (otherCount X i : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) := by
      rw [← activationE_smul, ← activationE_smul]
      refine activationE_mono p hp _ _ (fun X => ?_)
      have := h_diff k (otherCount X i) hk
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left this hi.le
    linarith
  · -- (c)
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hD : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [condAcc_eq k hk p i hi.ne']
    obtain ⟨_, hfc⟩ := fc n k hk p hp hsum i hi
    obtain ⟨hsc, _⟩ := sc n k hk p hp hsum i hi
    have hfc1 := (fc n k hk p hp hsum i hi).1
    have hS : ∑ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
        (if X j = true ∧ k ≤ otherCount X i then 1 else 0) /
          ((otherCount X i : ℝ) * ((otherCount X i : ℝ) + 1))) =
        (activationE p (fun X => min (k : ℝ) (otherCount X i : ℝ)) -
          ((k : ℝ) - p i) * activationE p (fun X => StaticProphetSec.AR k (otherCount X i))) /
          (k : ℝ) := by
      rw [← hfc, ← hfc1]; field_simp
    have hB : activationE p (fun X => if k - 1 ≤ otherCount X i then
        1 / ((otherCount X i : ℝ) + 1) else 0) =
        (activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) -
          activationE p (fun X => if (otherCount X i : ℤ) ≤ (k : ℤ) - 2 then 1 else 0)) /
          (k : ℝ) := by
      rw [eq_div_iff hk0, mul_comm, hsc]; ring
    have hG : activationE p (gX k p i) =
        activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) -
        ((k : ℝ) * p i / (2 * (k : ℝ) + 1)) *
          activationE p (fun X => if k - 1 ≤ otherCount X i then
            1 / ((otherCount X i : ℝ) + 1) else 0) +
        ((k : ℝ) / (2 * (k : ℝ) + 1)) *
          ∑ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
            (if X j = true ∧ k ≤ otherCount X i then 1 else 0) /
              ((otherCount X i : ℝ) * ((otherCount X i : ℝ) + 1))) := by
      unfold gX
      rw [activationE_add_smul, activationE_sub, activationE_smul]
      congr 2
      rw [activationE_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [activationE_smul]
    have hH : activationE p (fun X => h k (otherCount X i)) =
        ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) *
          activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) +
        1 / (2 * (k : ℝ) + 1) * activationE p (fun X => min (k : ℝ) (otherCount X i : ℝ)) := by
      unfold activationE h
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun X _ => ?_)
      field_simp
    rw [hG, hS, hB, hH]
    field_simp
    ring
