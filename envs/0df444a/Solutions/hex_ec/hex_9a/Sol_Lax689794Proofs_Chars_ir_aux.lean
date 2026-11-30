-- Prove2me | solution 1 for Lax689794Proofs.Chars.ir_aux
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:12:05.717705+00:00
-- url     : https://prove2.me/submissions/93089786-9dbe-460e-b652-3cfd3bb46960

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

-- Lax689794Proofs.Seq.Stack
section SourceModule3

/-! ### `Lax689794Proofs.Seq.Basic` -/

section

/-!
# Typical sequences (Bodlaender–Kloks, §3): the two reduction operations

Integer sequences are `List ℕ`.  This file defines the two operations of Def. 3.5
(remove a consecutive repetition; the *typical operation*) as one reduction step `Red`,
its reflexive-transitive closure `Reach`, the normal forms `NF` ("no operation possible
any more"), and an index view (`Dup`, `Win`) of the same notions.
-/

namespace Lax689794Proofs.Seq

theorem InR.left (x y : ℕ) : InR x x y := by unfold InR; omega

theorem InR.right (x y : ℕ) : InR y x y := by unfold InR; omega

theorem InR.self_iff {z x : ℕ} : InR z x x ↔ z = x := by unfold InR; omega

/-- Iterating the operations. -/
abbrev Reach : List ℕ → List ℕ → Prop := Relation.ReflTransGen Red

theorem Red.length_lt {a b : List ℕ} (h : Red a b) : b.length < a.length := by
  cases h with
  | dup l x r => simp
  | typ l x m y r hm _ =>
    have : 0 < m.length := List.length_pos_iff.mpr hm
    simp; omega

theorem Red.append_left (c : List ℕ) {a b : List ℕ} (h : Red a b) : Red (c ++ a) (c ++ b) := by
  cases h with
  | dup l x r => simpa [List.append_assoc] using Red.dup (c ++ l) x r
  | typ l x m y r hm hz => simpa [List.append_assoc] using Red.typ (c ++ l) x m y r hm hz

theorem Red.append_right (c : List ℕ) {a b : List ℕ} (h : Red a b) : Red (a ++ c) (b ++ c) := by
  cases h with
  | dup l x r => simpa [List.append_assoc] using Red.dup l x (r ++ c)
  | typ l x m y r hm hz => simpa [List.append_assoc] using Red.typ l x m y (r ++ c) hm hz

theorem NF.append_left {a b : List ℕ} (h : NF (a ++ b)) : NF a := fun _ hc =>
  h _ (hc.append_right b)

theorem NF.append_right {a b : List ℕ} (h : NF (a ++ b)) : NF b := fun _ hc =>
  h _ (hc.append_left a)

theorem nf_nil : NF [] := by
  intro b h; have := h.length_lt; simp at this

theorem exists_nf_aux : ∀ (n : ℕ) (a : List ℕ), a.length = n → ∃ b, Reach a b ∧ NF b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn
    by_cases h : NF a
    · exact ⟨a, Relation.ReflTransGen.refl, h⟩
    · simp only [NF, not_forall, not_not] at h
      obtain ⟨c, hc⟩ := h
      obtain ⟨b, hb, hnf⟩ := ih c.length (hn ▸ hc.length_lt) c rfl
      exact ⟨b, Relation.ReflTransGen.head hc hb, hnf⟩

/-- Some normal form is reachable (the operations terminate). -/
theorem exists_nf (a : List ℕ) : ∃ b, Reach a b ∧ NF b := exists_nf_aux _ a rfl

/-! ### The index view -/

/-- Entry `i` of `a` (`0` outside the range). -/
def ent (a : List ℕ) (i : ℕ) : ℕ := a.getD i 0

theorem ent_append_left {a : List ℕ} (b : List ℕ) {i : ℕ} (h : i < a.length) :
    ent (a ++ b) i = ent a i := by
  unfold ent; exact List.getD_append _ _ _ _ h

theorem ent_append_right (a : List ℕ) {b : List ℕ} {i : ℕ} (h : a.length ≤ i) :
    ent (a ++ b) i = ent b (i - a.length) := by
  unfold ent; exact List.getD_append_right _ _ _ _ h

@[simp] theorem ent_cons_zero (x : ℕ) (a : List ℕ) : ent (x :: a) 0 = x := by
  simp [ent]

@[simp] theorem ent_cons_succ (x : ℕ) (a : List ℕ) (i : ℕ) : ent (x :: a) (i + 1) = ent a i := by
  simp [ent]

theorem ent_eq_getElem {a : List ℕ} {i : ℕ} (h : i < a.length) : ent a i = a[i] := by
  unfold ent; exact List.getD_eq_getElem _ _ h

theorem ent_mem {a : List ℕ} {i : ℕ} (h : i < a.length) : ent a i ∈ a := by
  rw [ent_eq_getElem h]; exact List.getElem_mem h

/-- A repetition at index `k`. -/
def Dup (a : List ℕ) (k : ℕ) : Prop := k + 1 < a.length ∧ ent a k = ent a (k + 1)

/-- A window: indices `k < j` with `j - k ≥ 2` whose interior lies between the endpoints. -/
def Win (a : List ℕ) (k j : ℕ) : Prop :=
  k + 2 ≤ j ∧ j < a.length ∧ ∀ m, k < m → m < j → InR (ent a m) (ent a k) (ent a j)

theorem red_witness {a b : List ℕ} (h : Red a b) : (∃ k, Dup a k) ∨ ∃ k j, Win a k j := by
  cases h with
  | dup l x r =>
    left; refine ⟨l.length, ?_, ?_⟩
    · simp
    · rw [ent_append_right _ (Nat.le_refl _), ent_append_right _ (by omega)]; simp
  | typ l x m y r hm hz =>
    right
    have hmpos : 0 < m.length := List.length_pos_iff.mpr hm
    refine ⟨l.length, l.length + m.length + 1, by omega, by simp; omega, ?_⟩
    intro q hq1 hq2
    have e1 : ent (l ++ x :: (m ++ y :: r)) l.length = x := by
      rw [ent_append_right _ (Nat.le_refl _)]; simp
    have e2 : ent (l ++ x :: (m ++ y :: r)) (l.length + m.length + 1) = y := by
      rw [ent_append_right _ (by omega)]
      have : l.length + m.length + 1 - l.length = m.length + 1 := by omega
      rw [this]; simp only [ent_cons_succ]
      rw [ent_append_right _ (Nat.le_refl _)]; simp
    have e3 : ent (l ++ x :: (m ++ y :: r)) q = ent m (q - l.length - 1) := by
      rw [ent_append_right _ (by omega)]
      have : q - l.length = (q - l.length - 1) + 1 := by omega
      rw [this]; simp only [ent_cons_succ]
      rw [ent_append_left _ (by omega)]; simp
    rw [e1, e2, e3]
    exact hz _ (ent_mem (by omega))

theorem exists_red_of_dup {a : List ℕ} {k : ℕ} (h : Dup a k) : ∃ b, Red a b := by
  obtain ⟨hk, he⟩ := h
  rw [ent_eq_getElem (by omega), ent_eq_getElem hk] at he
  have h1 : a = a.take k ++ a[k] :: a[k] :: a.drop (k + 1 + 1) := by
    calc a = a.take k ++ a.drop k := (List.take_append_drop k a).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), ← he]
  have := Red.dup (a.take k) a[k] (a.drop (k + 1 + 1))
  rw [← h1] at this
  exact ⟨_, this⟩

theorem exists_red_of_win {a : List ℕ} {k j : ℕ} (h : Win a k j) : ∃ b, Red a b := by
  obtain ⟨hkj, hj, hz⟩ := h
  set m := (a.drop (k + 1)).take (j - k - 1) with hm
  have hmlen : m.length = j - k - 1 := by
    rw [hm]; simp; omega
  have hdrop : a.drop (k + 1) = m ++ a.drop j := by
    rw [hm]
    conv_lhs => rw [← List.take_append_drop (j - k - 1) (a.drop (k + 1))]
    rw [List.drop_drop]
    congr 2; omega
  have h1 : a = a.take k ++ ent a k :: (m ++ ent a j :: a.drop (j + 1)) := by
    calc a = a.take k ++ a.drop k := (List.take_append_drop k a).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons (by omega), hdrop, ent_eq_getElem (by omega),
          List.drop_eq_getElem_cons hj, ent_eq_getElem hj]
  have hm0 : m ≠ [] := by
    intro h0; rw [h0] at hmlen; simp at hmlen; omega
  have hmz : ∀ z ∈ m, InR z (ent a k) (ent a j) := by
    intro z hz'
    rw [hm] at hz'
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hz'
    have hu' : u < j - k - 1 := by simp at hu; omega
    simp only [List.getElem_take, List.getElem_drop]
    rw [← ent_eq_getElem (by omega)]
    exact hz _ (by omega) (by omega)
  have := Red.typ (a.take k) (ent a k) m (ent a j) (a.drop (j + 1)) hm0 hmz
  rw [← h1] at this
  exact ⟨_, this⟩

theorem nf_iff {a : List ℕ} : NF a ↔ (∀ k, ¬ Dup a k) ∧ ∀ k j, ¬ Win a k j := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k j hw => ?_⟩
    · obtain ⟨b, hb⟩ := exists_red_of_dup hk; exact h b hb
    · obtain ⟨b, hb⟩ := exists_red_of_win hw; exact h b hb
  · rintro ⟨h1, h2⟩ b hb
    rcases red_witness hb with ⟨k, hk⟩ | ⟨k, j, hw⟩
    · exact h1 k hk
    · exact h2 k j hw

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Seq.Stack` -/

section

/-!
# The stack algorithm computing the typical sequence

`typical a` is a left fold of `push` over `a`; the intermediate state is always a normal
form.  `push t y` cuts the stack back to the *leftmost* index `i` whose entry `t_i` "sees"
the rest of the stack `t_{i+1}, …` inside the interval spanned by `t_i` and the new entry `y`,
and then appends `y`.
-/

namespace Lax689794Proofs.Seq

/-- Index `i` is a *candidate* for the new entry `y`: everything above it lies between `t_i` and
`y`. -/
def Cand (t : List ℕ) (i y : ℕ) : Prop :=
  ∀ k, i < k → k < t.length → InR (ent t k) (ent t i) y

theorem cand_cons_zero {x : ℕ} {t : List ℕ} {y : ℕ} :
    Cand (x :: t) 0 y ↔ ∀ z ∈ t, InR z x y := by
  constructor
  · intro h z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hz
    have := h (u + 1) (by omega) (by simp; omega)
    rw [← ent_eq_getElem hu]; simpa using this
  · intro h k hk hk'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ent_cons_succ, ent_cons_zero]
    exact h _ (ent_mem (by simp at hk'; omega))

theorem cand_cons_succ {x : ℕ} {t : List ℕ} {i y : ℕ} :
    Cand (x :: t) (i + 1) y ↔ Cand t i y := by
  constructor
  · intro h k hk hk'
    have := h (k + 1) (by omega) (by simp; omega)
    simpa using this
  · intro h k hk hk'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ent_cons_succ]
    exact h _ (by omega) (by simp at hk'; omega)

theorem cut_spec {t : List ℕ} {y : ℕ} (h0 : t ≠ []) (hy : t ≠ [y]) :
    ∃ i, i < t.length ∧ Cand t i y ∧ (∀ i' < i, ¬ Cand t i' y) ∧ cut t y = t.take (i + 1) := by
  induction t with
  | nil => exact absurd rfl h0
  | cons x t0 ih =>
    by_cases h : ∀ z ∈ t0, InR z x y
    · have hc : cut (x :: t0) y = [x] := by
        rw [cut, if_pos h, if_neg]
        rintro ⟨h1, h2⟩; subst h1; subst h2; exact hy rfl
      exact ⟨0, by simp, cand_cons_zero.mpr h, fun i' hi' => absurd hi' (by omega), by simp [hc]⟩
    · have hc : cut (x :: t0) y = x :: cut t0 y := by rw [cut, if_neg h]
      have ht0 : t0 ≠ [] := by
        rintro rfl; exact h (by simp)
      have ht0y : t0 ≠ [y] := by
        rintro rfl; exact h (by simp [InR.right])
      obtain ⟨i, hi, hci, hli, hcut⟩ := ih ht0 ht0y
      refine ⟨i + 1, by simp; omega, cand_cons_succ.mpr hci, ?_, ?_⟩
      · intro i' hi'
        cases i' with
        | zero => exact fun hc0 => h (cand_cons_zero.mp hc0)
        | succ i'' => exact fun hc' => hli i'' (by omega) (cand_cons_succ.mp hc')
      · rw [hc, hcut]; simp

theorem push_eq {t : List ℕ} {y i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y]) (hi : i < t.length)
    (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y) : push t y = t.take (i + 1) ++ [y] := by
  obtain ⟨i0, hi0, hc0, hl0, hcut⟩ := cut_spec h0 hy
  have : i = i0 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hl0 i hlt hc
    · exact hl i0 hgt hc0
  subst this
  simp [push, hcut]

theorem push_nil (y : ℕ) : push [] y = [y] := by simp [push, cut]

theorem push_single_self (y : ℕ) : push [y] y = [y] := by simp [push, cut]

theorem push_getLast (t : List ℕ) (y : ℕ) : (push t y).getLast? = some y := by simp [push]

theorem nf_singleton (x : ℕ) : NF [x] := by
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hw => ?_⟩
  · have := hk.1; simp at this
  · have := hw.2.1; have := hw.1; simp at *; omega

/-! ### Entries of `t.take (i+1) ++ [y]` -/

theorem ent_take {t : List ℕ} {n m : ℕ} (h : m < n) : ent (t.take n) m = ent t m := by
  unfold ent
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem ent_top {t : List ℕ} {i y m : ℕ} (hi : i < t.length) (hm : m ≤ i) :
    ent (t.take (i + 1) ++ [y]) m = ent t m := by
  rw [ent_append_left _ (by simp; omega), ent_take (by omega)]

theorem ent_top_new {t : List ℕ} {i y : ℕ} (hi : i < t.length) :
    ent (t.take (i + 1) ++ [y]) (i + 1) = y := by
  have hl : (t.take (i + 1)).length = i + 1 := by simp; omega
  rw [ent_append_right _ (by omega), hl]
  simp

/-! ### `push` preserves normal forms -/

theorem nf_push {t : List ℕ} (ht : NF t) (y : ℕ) : NF (push t y) := by
  by_cases h0 : t = []
  · subst h0; rw [push_nil]; exact nf_singleton y
  by_cases hy : t = [y]
  · subst hy; rw [push_single_self]; exact nf_singleton y
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hp : push t y = t.take (i + 1) ++ [y] := by simp [push, hcut]
  rw [hp]
  have ht' := nf_iff.mp ht
  obtain ⟨hd, hw⟩ := ht'
  have hlen : (t.take (i + 1) ++ [y]).length = i + 2 := by simp; omega
  have e1 : ∀ m ≤ i, ent (t.take (i + 1) ++ [y]) m = ent t m := fun m hm => ent_top hi hm
  have e2 : ent (t.take (i + 1) ++ [y]) (i + 1) = y := ent_top_new hi
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hwin => ?_⟩
  · obtain ⟨hk1, hk2⟩ := hk
    rw [hlen] at hk1
    by_cases hki : k + 1 ≤ i
    · rw [e1 k (by omega), e1 (k + 1) hki] at hk2
      exact hd k ⟨by omega, hk2⟩
    · have hk : k = i := by omega
      subst hk
      rw [e1 k le_rfl, e2] at hk2
      by_cases hlt : k + 1 < t.length
      · have := hc (k + 1) (by omega) hlt
        rw [hk2] at this
        have := InR.self_iff.mp this
        exact hd k ⟨hlt, by rw [hk2, this]⟩
      · have hlen1 : t.length = k + 1 := by omega
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
          simp at hk2; exact hy (by rw [hk2])
        · apply hl (k - 1) (by omega)
          intro m hm1 hm2
          have : m = k := by omega
          subst this
          rw [hk2]; exact InR.right _ _
  · obtain ⟨hk1, hj, hwin⟩ := hwin
    rw [hlen] at hj
    by_cases hji : j ≤ i
    · apply hw k j
      refine ⟨hk1, by omega, fun m hm1 hm2 => ?_⟩
      have := hwin m hm1 hm2
      rwa [e1 m (by omega), e1 k (by omega), e1 j hji] at this
    · have hj' : j = i + 1 := by omega
      subst hj'
      apply hl k (by omega)
      intro m hm1 hm2
      by_cases hmi : m ≤ i
      · have := hwin m hm1 (by omega)
        rwa [e1 m hmi, e1 k (by omega), e2] at this
      · have h1 := hc m (by omega) hm2
        have h2 := hwin i (by omega) (by omega)
        rw [e1 i le_rfl, e1 k (by omega), e2] at h2
        unfold InR at *; omega

/-! ### The fixed points of `push` -/

/-- Appending to a normal form that stays a normal form is `push`. -/
theorem push_of_nf {t : List ℕ} {y : ℕ} (h : NF (t ++ [y])) : push t y = t ++ [y] := by
  by_cases h0 : t = []
  · subst h0; simp [push_nil]
  by_cases hy : t = [y]
  · subst hy
    exfalso; exact ((nf_iff.mp h).1 0) ⟨by simp, by simp [ent]⟩
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hin : i = t.length - 1 := by
    by_contra hne
    have hlt : i + 1 < t.length := by omega
    apply (nf_iff.mp h).2 i t.length
    refine ⟨by omega, by simp, fun m hm1 hm2 => ?_⟩
    rw [ent_append_left _ hm2, ent_append_left _ hi, ent_append_right _ (le_refl _)]
    simpa using hc m hm1 hm2
  have : t.length - 1 + 1 = t.length := by omega
  rw [push, hcut, hin, this, List.take_length]

/-- Pushing the current top of a normal form changes nothing. -/
theorem push_of_last {t : List ℕ} {y : ℕ} (ht : NF t) (hlast : t.getLast? = some y) :
    push t y = t := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  by_cases hys : ys = []
  · subst hys; exact push_single_self y
  have h0 : ys ++ [y] ≠ [] := by simp
  have hy : ys ++ [y] ≠ [y] := by simpa using hys
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hn : 1 ≤ ys.length := List.length_pos_iff.mpr hys
  have hlen : (ys ++ [y]).length = ys.length + 1 := by simp
  have hly : ent (ys ++ [y]) ys.length = y := by
    rw [ent_append_right _ (le_refl _)]; simp
  have hin : i = ys.length - 1 := by
    apply le_antisymm
    · by_contra hne
      apply hl (ys.length - 1) (by omega)
      intro k hk1 hk2
      have : k = ys.length := by omega
      subst this; rw [hly]; exact InR.right _ _
    · by_contra hne
      apply (nf_iff.mp ht).2 i ys.length
      refine ⟨by omega, by omega, fun m hm1 hm2 => ?_⟩
      rw [hly]; exact hc m hm1 (by omega)
  have : ys.length - 1 + 1 = ys.length := by omega
  rw [push, hcut, hin, this, List.take_append_of_le_length (le_refl _), List.take_length]

/-! ### Absorption: pushing an entry that the cut index of `y` already sees changes nothing -/

theorem push_push {t : List ℕ} (ht : NF t) {y z i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y])
    (hi : i < t.length) (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y)
    (hz : InR z (ent t i) y) : push (push t z) y = push t y := by
  have hpy : push t y = t.take (i + 1) ++ [y] := push_eq h0 hy hi hc hl
  by_cases htz : t = [z]
  · subst htz; rw [push_single_self]
  obtain ⟨j, hj, hcj, hlj, hcutj⟩ := cut_spec h0 htz
  have hpz : push t z = t.take (j + 1) ++ [z] := by simp [push, hcutj]
  have hlen' : (t.take (j + 1) ++ [z]).length = j + 2 := by simp; omega
  have e1 : ∀ m ≤ j, ent (t.take (j + 1) ++ [z]) m = ent t m := fun m hm => ent_top hj hm
  have e2 : ent (t.take (j + 1) ++ [z]) (j + 1) = z := ent_top_new hj
  have ht'0 : t.take (j + 1) ++ [z] ≠ [] := by
    intro h; rw [h] at hlen'; simp at hlen'
  have ht'y : t.take (j + 1) ++ [z] ≠ [y] := by
    intro h; rw [h] at hlen'; simp at hlen'
  rw [hpz]
  by_cases hij : i ≤ j
  · have hc' : Cand (t.take (j + 1) ++ [z]) i y := by
      intro k hk1 hk2
      by_cases hkj : k ≤ j
      · rw [e1 k hkj, e1 i hij]; exact hc k hk1 (by omega)
      · have : k = j + 1 := by omega
        rw [this, e2, e1 i hij]; exact hz
    have hl' : ∀ i' < i, ¬ Cand (t.take (j + 1) ++ [z]) i' y := by
      intro i' hi' hcand
      apply hl i' hi'
      intro k hk1 hk2
      by_cases hkj : k ≤ j
      · rw [← e1 k hkj, ← e1 i' (by omega)]; exact hcand k hk1 (by omega)
      · have h1 := hcj k (by omega) hk2
        have h2 := hcand j (by omega) (by omega)
        have h3 := hcand (j + 1) (by omega) (by omega)
        rw [e1 j le_rfl, e1 i' (by omega)] at h2
        rw [e2, e1 i' (by omega)] at h3
        unfold InR at *; omega
    rw [push_eq ht'0 ht'y (by omega) hc' hl', hpy]
    congr 1
    rw [List.take_append_of_le_length (by simp; omega), List.take_take]
    congr 1; omega
  · have hji : j < i := by omega
    have h1 : InR (ent t i) (ent t j) z := hcj i hji hi
    have hzeq : ent t i = z := by
      by_contra hne
      apply hl j hji
      intro k hk1 hk2
      have h2 := hcj k hk1 hk2
      unfold InR at *; omega
    have hij1 : i = j + 1 := by
      by_contra hne
      have hwin : Win t j i := ⟨by omega, hi, fun m hm1 hm2 => by
        have := hcj m hm1 (by omega); rw [hzeq]; exact this⟩
      exact (nf_iff.mp ht).2 j i hwin
    subst hij1
    have hc' : Cand (t.take (j + 1) ++ [z]) (j + 1) y := fun k hk1 hk2 => by omega
    have hl' : ∀ i' < j + 1, ¬ Cand (t.take (j + 1) ++ [z]) i' y := by
      intro i' hi' hcand
      apply hl i' (by omega)
      intro k hk1 hk2
      have h3 := hcand (j + 1) (by omega) (by omega)
      rw [e2, e1 i' (by omega)] at h3
      by_cases hkj : k ≤ j
      · rw [← e1 k hkj, ← e1 i' (by omega)]; exact hcand k hk1 (by omega)
      · have h1 := hcj k (by omega) hk2
        have h2 : InR (ent t j) (ent t i') y := by
          by_cases hij' : i' = j
          · subst hij'; exact InR.left _ _
          · have := hcand j (by omega) (by omega)
            rwa [e1 j le_rfl, e1 i' (by omega)] at this
        unfold InR at *; omega
    rw [push_eq ht'0 ht'y (by omega) hc' hl', hpy]
    congr 1
    have hh : (t.take (j + 1) ++ [z]).take (j + 1 + 1) = t.take (j + 1 + 1) := by
      rw [List.take_of_length_le (by omega), List.take_succ_eq_append_getElem (i := j + 1) (by omega),
        ← ent_eq_getElem (by omega), hzeq]
    rw [hh]

/-! ### Skipping a window -/

theorem foldl_push_inv {t : List ℕ} {x y i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y])
    (hi : i < t.length) (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y)
    (hx : InR x (ent t i) y) :
    ∀ (m t' : List ℕ), NF t' → push t' y = push t y → (∀ w ∈ m, InR w x y) →
      NF (m.foldl push t') ∧ push (m.foldl push t') y = push t y := by
  intro m
  induction m with
  | nil => intro t' h1 h2 _; exact ⟨h1, h2⟩
  | cons w m ih =>
    intro t' h1 h2 hm
    have hpy : push t y = t.take (i + 1) ++ [y] := push_eq h0 hy hi hc hl
    have hlen : (push t y).length = i + 2 := by rw [hpy]; simp; omega
    have ht'0 : t' ≠ [] := by
      rintro rfl; rw [push_nil] at h2; rw [← h2] at hlen; simp at hlen
    have ht'y : t' ≠ [y] := by
      rintro rfl; rw [push_single_self] at h2; rw [← h2] at hlen; simp at hlen
    obtain ⟨i', hi', hc', hl', hcut'⟩ := cut_spec ht'0 ht'y
    have hpy' : push t' y = t'.take (i' + 1) ++ [y] := by simp [push, hcut']
    have htk : t'.take (i' + 1) = t.take (i + 1) := by
      rw [hpy'] at h2; rw [hpy] at h2; exact List.append_cancel_right h2
    have hii : i' = i := by
      have := congrArg List.length htk
      simp at this; omega
    subst hii
    have hent : ent t' i' = ent t i' := by
      have := congrArg (fun l => ent l i') htk
      simp only [ent_take (Nat.lt_succ_self i')] at this
      exact this
    have hw : InR w (ent t' i') y := by
      have := hm w (List.mem_cons_self ..)
      rw [hent]; unfold InR at *; omega
    have hnf' : NF t' := h1
    have hpp := push_push hnf' ht'0 ht'y hi' hc' hl' hw
    refine ih (push t' w) (nf_push h1 w) ?_ (fun w' hw' => hm w' (List.mem_cons_of_mem _ hw'))
    rw [hpp, h2]

theorem foldl_push_window {t : List ℕ} (ht : NF t) {x y : ℕ} (hlast : t.getLast? = some x)
    (m : List ℕ) (hm : ∀ z ∈ m, InR z x y) : (m ++ [y]).foldl push t = push t y := by
  by_cases hty : t = [y]
  · subst hty
    have hx : x = y := by simpa using hlast.symm
    subst hx
    have : ∀ m : List ℕ, (∀ z ∈ m, InR z x x) → (m ++ [x]).foldl push [x] = push [x] x := by
      intro m
      induction m with
      | nil => intro _; rfl
      | cons w m ih =>
        intro hm
        have hw : w = x := InR.self_iff.mp (hm w (List.mem_cons_self ..))
        subst hw
        simp only [List.cons_append, List.foldl_cons, push_single_self] at *
        exact ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))
    exact this m hm
  · have h0 : t ≠ [] := by rintro rfl; simp at hlast
    obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hty
    have hx : InR x (ent t i) y := by
      have hlt : t.length - 1 < t.length := by have := List.length_pos_iff.mpr h0; omega
      have hxe : ent t (t.length - 1) = x := by
        rw [ent_eq_getElem hlt]
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt] at hlast
        exact Option.some.inj hlast
      by_cases hin : i = t.length - 1
      · rw [← hin] at hxe; rw [← hxe]; exact InR.left _ _
      · have := hc (t.length - 1) (by omega) hlt
        rwa [hxe] at this
    have := (foldl_push_inv h0 hty hi hc hl hx m t ht rfl hm).2
    rw [List.foldl_append]
    simpa using this

end Lax689794Proofs.Seq

end

end SourceModule3

-- Lax689794Proofs.Seq.Typical
section SourceModule4

/-!
# Lemma 3.2: the typical sequence is uniquely defined

`typical` (a stack algorithm, see `Stack.lean`) computes the *unique* normal form reachable
from `a` by the two operations of Def. 3.5.  The paper's proof is one line ("removability of
`a_k` is preserved by every operation"), which is not literally true at the level of
positions (two equal entries may each be removable, and removing one makes the other
irremovable); the real content is the confluence of the rewriting system, which is proved
here through the invariance of the stack algorithm under every single step
(`typical_red`, using the absorption lemma `push_push`).
-/

namespace Lax689794Proofs.Seq

theorem foldl_push_nf {t : List ℕ} (ht : NF t) (a : List ℕ) : NF (a.foldl push t) := by
  induction a generalizing t with
  | nil => exact ht
  | cons y a ih => exact ih (nf_push ht y)

theorem nf_typical (a : List ℕ) : NF (typical a) := foldl_push_nf nf_nil a

theorem typical_append (a b : List ℕ) : typical (a ++ b) = b.foldl push (typical a) := by
  simp [typical, List.foldl_append]

theorem typical_concat (a : List ℕ) (y : ℕ) : typical (a ++ [y]) = push (typical a) y := by
  simp [typical_append]

@[simp] theorem typical_nil : typical [] = [] := rfl

theorem typical_of_nf {a : List ℕ} (h : NF a) : typical a = a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a y ih =>
    rw [typical_concat, ih h.append_left]
    exact push_of_nf h

theorem typical_singleton (x : ℕ) : typical [x] = [x] := by
  have := typical_concat [] x
  rw [List.nil_append, typical_nil, push_nil] at this
  exact this

/-- The stack invariant of one step: the algorithm cannot tell `a` from `b`. -/
theorem typical_red {a b : List ℕ} (h : Red a b) : typical a = typical b := by
  cases h with
  | dup l x r =>
    have e1 : l ++ x :: x :: r = (l ++ [x]) ++ (x :: r) := by simp
    have e2 : l ++ x :: r = (l ++ [x]) ++ r := by simp
    have hnf : NF (typical (l ++ [x])) := nf_typical _
    have hlast : (typical (l ++ [x])).getLast? = some x := by
      rw [typical_concat]; exact push_getLast _ _
    rw [e1, e2, typical_append (l ++ [x]) (x :: r), typical_append (l ++ [x]) r]
    simp only [List.foldl_cons]
    rw [push_of_last hnf hlast]
  | typ l x m y r hm hz =>
    have e1 : l ++ x :: (m ++ y :: r) = (l ++ [x]) ++ ((m ++ [y]) ++ r) := by simp
    have e2 : l ++ x :: y :: r = (l ++ [x]) ++ (y :: r) := by simp
    have hnf : NF (typical (l ++ [x])) := nf_typical _
    have hlast : (typical (l ++ [x])).getLast? = some x := by
      rw [typical_concat]; exact push_getLast _ _
    rw [e1, e2, typical_append (l ++ [x]) ((m ++ [y]) ++ r), typical_append (l ++ [x]) (y :: r),
      List.foldl_append, foldl_push_window hnf hlast m hz]
    simp

theorem typical_reach {a b : List ℕ} (h : Reach a b) : typical a = typical b := by
  induction h with
  | refl => rfl
  | tail _ hr ih => rw [ih, typical_red hr]

/-- The typical sequence is reachable from `a` by the two operations. -/
theorem reach_typical (a : List ℕ) : Reach a (typical a) := by
  obtain ⟨b, hab, hb⟩ := exists_nf a
  have : typical a = b := by rw [typical_reach hab, typical_of_nf hb]
  rw [this]; exact hab

/-- **Lemma 3.2**: any normal form reachable from `a` is `typical a`. -/
theorem eq_typical_of_reach_nf {a b : List ℕ} (h : Reach a b) (hb : NF b) : b = typical a := by
  rw [typical_reach h, typical_of_nf hb]

end Lax689794Proofs.Seq

end SourceModule4

-- Lax689794Proofs.Seq.Concat
section SourceModule9

/-!
# Concatenation and splits (Lemmas 3.17–3.20, Def. 3.10)

Concatenation `∘ab` of the paper is `a ++ b`.
-/

namespace Lax689794Proofs.Seq

/-! ### Splits (Def. 3.10) -/

/-- A split of the first type: `δ₁ = (a₁..a_f)`, `δ₂ = (a_f..a_n)` (`1 ≤ f ≤ n`). -/
def Split1 (a d1 d2 : List ℕ) : Prop :=
  ∃ f, 1 ≤ f ∧ f ≤ a.length ∧ d1 = a.take f ∧ d2 = a.drop (f - 1)

/-- A split of the second type: `δ₁ = (a₁..a_f)`, `δ₂ = (a_{f+1}..a_n)` (`1 ≤ f < n`, so that
`δ₂` is a sequence). -/
def Split2 (a d1 d2 : List ℕ) : Prop :=
  ∃ f, 1 ≤ f ∧ f < a.length ∧ d1 = a.take f ∧ d2 = a.drop f

theorem mem_splits1 {a d1 d2 : List ℕ} : (d1, d2) ∈ splits1 a ↔ Split1 a d1 d2 := by
  unfold splits1 Split1
  simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨f, h1, h2, rfl, rfl⟩
  · rintro ⟨f, h1, h2, rfl, rfl⟩; exact ⟨f, ⟨h1, h2⟩, rfl, rfl⟩

theorem mem_splits2 {a d1 d2 : List ℕ} : (d1, d2) ∈ splits2 a ↔ Split2 a d1 d2 := by
  unfold splits2 Split2
  simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨f, h1, h2, rfl, rfl⟩
  · rintro ⟨f, h1, h2, rfl, rfl⟩; exact ⟨f, ⟨h1, h2⟩, rfl, rfl⟩

theorem mem_splits {a d1 d2 : List ℕ} :
    (d1, d2) ∈ splits a ↔ Split1 a d1 d2 ∨ Split2 a d1 d2 := by
  unfold splits; rw [Finset.mem_union, mem_splits1, mem_splits2]

/-! ### Lemma 3.20 -/

/-- The pieces of a split of a normal form are normal forms. -/
theorem nf_of_split {t d1 d2 : List ℕ} (ht : NF t) (h : Split1 t d1 d2 ∨ Split2 t d1 d2) :
    NF d1 ∧ NF d2 := by
  rcases h with ⟨f, -, -, rfl, rfl⟩ | ⟨f, -, -, rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [← List.take_append_drop f t] at ht; exact ht.append_left
    · rw [← List.take_append_drop (f - 1) t] at ht; exact ht.append_right
  · refine ⟨?_, ?_⟩
    · rw [← List.take_append_drop f t] at ht; exact ht.append_left
    · rw [← List.take_append_drop f t] at ht; exact ht.append_right

end Lax689794Proofs.Seq

end SourceModule9

-- Lax689794Proofs.Seq.Symmetry
section SourceModule10

/-!
# Symmetries of `τ` (Althaus–Ziegler (H1), (H3))

* reversal: `typical a.reverse = (typical a).reverse`;
* shift: `typical (a.map (· + c)) = (typical a).map (· + c)` (and the subtraction version).
-/

namespace Lax689794Proofs.Seq

/-! ### Reversal -/

/-! ### Shifting by a constant -/

theorem ent_map_add {a : List ℕ} {c i : ℕ} (h : i < a.length) :
    ent (a.map (· + c)) i = ent a i + c := by
  rw [ent_eq_getElem (by simpa using h), ent_eq_getElem h]; simp

theorem InR.add_iff {z x y c : ℕ} : InR (z + c) (x + c) (y + c) ↔ InR z x y := by
  unfold InR; omega

theorem nf_map_add {a : List ℕ} (c : ℕ) (h : NF a) : NF (a.map (· + c)) := by
  obtain ⟨hd, hw⟩ := nf_iff.mp h
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hwin => ?_⟩
  · obtain ⟨h1, h2⟩ := hk
    simp only [List.length_map] at h1
    rw [ent_map_add (by omega), ent_map_add h1] at h2
    exact hd k ⟨h1, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := hwin
    simp only [List.length_map] at h2
    apply hw k j
    refine ⟨h1, h2, fun m hm1 hm2 => ?_⟩
    have := h3 m hm1 hm2
    rw [ent_map_add (by omega), ent_map_add (by omega), ent_map_add h2] at this
    exact InR.add_iff.mp this

theorem Red.map_add {a b : List ℕ} (c : ℕ) (h : Red a b) :
    Red (a.map (· + c)) (b.map (· + c)) := by
  cases h with
  | dup l x r => simpa using Red.dup (l.map (· + c)) (x + c) (r.map (· + c))
  | typ l x m y r hm hz =>
    simpa using Red.typ (l.map (· + c)) (x + c) (m.map (· + c)) (y + c) (r.map (· + c))
      (by simpa using hm) (fun z hz' => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz'
        exact InR.add_iff.mpr (hz w hw))

theorem Reach.map_add {a b : List ℕ} (c : ℕ) (h : Reach a b) :
    Reach (a.map (· + c)) (b.map (· + c)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact ih.tail (hr.map_add c)

/-- (H3): `τ` commutes with adding a constant. -/
theorem typical_map_add (a : List ℕ) (c : ℕ) :
    typical (a.map (· + c)) = (typical a).map (· + c) :=
  (eq_typical_of_reach_nf ((reach_typical a).map_add c) (nf_map_add c (nf_typical a))).symm

end Lax689794Proofs.Seq

end SourceModule10

-- Lax689794Proofs.Chars.Norm
section SourceModule12

/-!
# The normal form `norm`: basic API and idempotence (work package C1)

* `keep S k` — the kid `k` of a run labelled `S` is *not* junk (a leaf run whose label lies in `S` is junk);
* `normF S y F` — `normNode` as a function of the *filtered* kids (`normNode_eq` is `rfl`);
* `Nf` — the syntactic normal forms; `norm_nf : Nf (norm q)`, `nf_norm : Nf q → norm q = q`, hence `norm_idem`;
* `verts_norm : verts (norm q) = verts q`, `S_norm : (norm q).S = q.S`;
* sorting API (`sortKids` is a stable merge sort on keys).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## `keep`, `normF` -/

theorem normL_eq_map (ks : List CT) : normL ks = ks.map norm := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [normL, ih]

theorem relabelL_eq_map (f : Finset ℕ → Finset ℕ) (ks : List CT) : relabelL f ks = ks.map (relabel f) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [relabelL, ih]

theorem relabel_node (f : Finset ℕ → Finset ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    relabel f (node S y ks) = node (f S) y (ks.map (relabel f)) := by
  simp [relabel, relabelL_eq_map]

theorem verts_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    verts (node S y ks) = S ∪ vertsL ks := rfl

theorem mem_vertsL {v : ℕ} {ks : List CT} : v ∈ vertsL ks ↔ ∃ k ∈ ks, v ∈ verts k := by
  induction ks with
  | nil => simp [vertsL]
  | cons k ks ih => simp [vertsL, ih]

theorem mem_verts {v : ℕ} {S : Finset ℕ} {y : List ℕ} {ks : List CT} :
    v ∈ verts (node S y ks) ↔ v ∈ S ∨ ∃ k ∈ ks, v ∈ verts k := by
  simp [verts_node, mem_vertsL]

theorem S_le_verts (k : CT) : k.S ⊆ verts k := by
  cases k; simp [S, verts]

/-! ## the sorting -/

/-! ## normal forms and idempotence -/

/-! ## `norm` keeps the vertices and the root label -/

end CT

end Lax689794Proofs.Chars

end SourceModule12

-- Lax689794Proofs.Chars.NormConn
section SourceModule25

/-!
# `Conn` and `norm` (work package C1)

* `Conn_relabel_erase`, `verts_relabel_erase` — forgetting a vertex keeps connectedness;
* `collapse` — a connected run tree all of whose vertices lie in its root label normalises to one leaf run;
* `Conn_norm` — `norm` preserves connectedness;
* `survivors_keys_distinct` — the un-pruned normalised kids of a connected run have pairwise distinct keys
  (this is why the sorting of `norm` is canonical on connected trees).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

theorem ConnL_iff {ks : List CT} : ConnL ks ↔ ∀ k ∈ ks, Conn k := by
  induction ks with
  | nil => simp [ConnL]
  | cons k ks ih => simp [ConnL, ih]

/-- The clauses of `Conn (node S y ks)`. -/
def KidsConn (S : Finset ℕ) (ks : List CT) : Prop :=
  ConnL ks ∧ (∀ k ∈ ks, ∀ v ∈ S, v ∈ verts k → v ∈ k.S) ∧
      ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ S)

/-! ## forgetting a vertex -/

/-! ## collapse -/

/-! ## survivors have distinct keys -/

/-! ## `norm` preserves `Conn` -/

end CT

end Lax689794Proofs.Chars

end SourceModule25

-- Lax689794Proofs.Chars.NormGood
section SourceModule28

/-!
# `norm` produces well-formed characteristics (work package C1)

`good_norm : Loc B q → Conn q → Good B (norm q)` — `Loc` is the local part of `Good` that survives relabelling
(labels in `B`, typical non-empty sequences at least `|S|`); the remaining clauses of `Good` (no prunable leaf kid,
single kids change label, strict key order, leaf runs have one entry) are *produced* by `norm`.
`maxEntry_norm_le : maxEntry (norm q) ≤ maxEntry q`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

theorem LocL_iff {B : Finset ℕ} {ks : List CT} : LocL B ks ↔ ∀ k ∈ ks, Loc B k := by
  induction ks with
  | nil => simp [LocL]
  | cons k ks ih => simp [LocL, ih]

/-! ## the largest entry -/

end CT

end Lax689794Proofs.Chars

end SourceModule28

-- Lax689794Proofs.Chars.IntroChains
section SourceModule29

/-!
# `allChains` enumerates exactly the nested chains (work package C4, part 1)

`mem_allChains`: `(chain, M) ∈ allChains S N` iff `chain` is a strictly decreasing sequence of subsets of `S`
containing `N` and `M` is a superset of `N` inside the last chain element (inside `S` if the chain is empty).

The enumeration `chainsGo` is a fuelled recursion; `chainsGo_iff` characterises its outputs for arbitrary fuel,
`bound` and accumulated `chain`, and the fuel `|S| + 1` of `allChains` is then shown not to cut any chain (a strictly
decreasing chain of subsets of `S` has at most `|S| + 1` elements).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## the candidates -/

theorem sort_sublist_of_subset {A B : Finset ℕ} (h : A ⊆ B) :
    (A.sort (· ≤ ·)).Sublist (B.sort (· ≤ ·)) := by
  have hf : (B.sort (· ≤ ·)).filter (fun x => decide (x ∈ A)) = A.sort (· ≤ ·) := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    · intro a b _ _ h1 h2; exact le_antisymm h1 h2
    · exact (Finset.pairwise_sort _ _).filter _
    · exact Finset.pairwise_sort _ _
    · rw [List.perm_ext_iff_of_nodup]
      · intro x
        simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
        exact ⟨fun hx => hx.2, fun hx => ⟨h hx, hx⟩⟩
      · exact (Finset.sort_nodup _ _).filter _
      · exact Finset.sort_nodup _ _
  rw [← hf]; exact List.filter_sublist

/-- The candidates are exactly the sets between `N` and `N ∪ S`. -/
theorem mem_chainCands {S N X : Finset ℕ} : X ∈ chainCands S N ↔ N ⊆ X ∧ X ⊆ N ∪ S := by
  unfold chainCands
  rw [List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [List.mem_sublists] at hc
    refine ⟨Finset.subset_union_left, Finset.union_subset Finset.subset_union_left ?_⟩
    intro x hx
    rw [List.mem_toFinset] at hx
    have := hc.subset hx
    rw [Finset.mem_sort, Finset.mem_sdiff] at this
    exact Finset.mem_union_right _ this.1
  · rintro ⟨h1, h2⟩
    refine ⟨(X \ N).sort (· ≤ ·), ?_, ?_⟩
    · rw [List.mem_sublists]
      apply sort_sublist_of_subset
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨?_, hx.2⟩
      rcases Finset.mem_union.1 (h2 hx.1) with h | h
      · exact absurd h hx.2
      · exact h
    · rw [Finset.sort_toFinset]; exact Finset.union_sdiff_of_subset h1

/-! ## the recursion `chainsGo` -/

/-- The chain conditions of an extension `l` below the bound `b`; `s` says that the first element must be strictly
inside `b` (the accumulated chain is non-empty). -/
def ChainOK (b : Finset ℕ) (s : Bool) : List (Finset ℕ) → Prop
  | [] => True
  | X :: r => X ⊆ b ∧ (s = true → X ⊂ b) ∧ ChainOK X true r

theorem chainsGo_iff (cands : List (Finset ℕ)) : ∀ (fuel : ℕ) (bound : Finset ℕ) (chain : List (Finset ℕ))
    (c : List (Finset ℕ)) (M : Finset ℕ),
    (c, M) ∈ chainsGo cands fuel bound chain ↔
      ∃ ext, c = chain ++ ext ∧ ext.length ≤ fuel ∧ (∀ X ∈ ext, X ∈ cands) ∧
        ChainOK bound (!chain.isEmpty) ext ∧ M ∈ cands ∧ M ⊆ ext.getLastD bound := by
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain c M
    simp only [chainsGo, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨M', ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨[], by simp, by simp, by simp, trivial, h1, by simpa using h2⟩
    · rintro ⟨ext, rfl, hl, -, -, hM, hsub⟩
      have : ext = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact ⟨M, ⟨hM, by simpa using hsub⟩, by simp, rfl⟩
  | succ fuel ih =>
    intro bound chain c M
    simp only [chainsGo, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq,
      List.mem_flatMap, Bool.and_eq_true, Bool.or_eq_true]
    constructor
    · rintro (⟨M', ⟨h1, h2⟩, rfl, rfl⟩ | ⟨X, ⟨hX, ⟨hXb, hs⟩⟩, hm⟩)
      · exact ⟨[], by simp, by simp, by simp, trivial, h1, by simpa using h2⟩
      · obtain ⟨ext', rfl, hl, hc, hok, hM, hsub⟩ := (ih X (chain ++ [X]) c M).1 hm
        have hne : (!(chain ++ [X]).isEmpty) = true := by simp
        rw [hne] at hok
        refine ⟨X :: ext', by simp, by simp; omega, ?_, ?_, hM, by rw [List.getLastD_cons]; exact hsub⟩
        · intro Y hY
          rcases List.mem_cons.1 hY with rfl | hY
          · exact hX
          · exact hc Y hY
        · refine ⟨hXb, ?_, hok⟩
          intro hs'
          rcases hs with h | h
          · simp [List.isEmpty_iff] at h hs'
            subst h; simp at hs'
          · exact h
    · rintro ⟨ext, rfl, hl, hc, hok, hM, hsub⟩
      cases ext with
      | nil => exact Or.inl ⟨M, ⟨hM, by simpa using hsub⟩, by simp, rfl⟩
      | cons X ext' =>
        right
        obtain ⟨hXb, hXs, hok'⟩ := hok
        refine ⟨X, ⟨hc X (by simp), hXb, ?_⟩, ?_⟩
        · by_cases hch : chain = []
          · left; simp [hch]
          · right; exact hXs (by simp [hch])
        · rw [ih X (chain ++ [X])]
          have hne : (!(chain ++ [X]).isEmpty) = true := by simp
          refine ⟨ext', by simp, by simp at hl; omega, fun Y hY => hc Y (by simp [hY]), ?_, hM, ?_⟩
          · rw [hne]; exact hok'
          · rw [List.getLastD_cons] at hsub; exact hsub

/-! ## chains are short -/

theorem chain_length_le {n : ℕ} : ∀ {l : List (Finset ℕ)}, l.IsChain (fun X Y => Y ⊂ X) →
    (∀ X ∈ l, X.card ≤ n) → l.length ≤ n + 1 := by
  intro l
  induction l generalizing n with
  | nil => intro _ _; simp
  | cons X r ih =>
    intro hc hn
    cases r with
    | nil => simp
    | cons Y r' =>
      rw [List.isChain_cons_cons] at hc
      have hXn := hn X (by simp)
      have hlt : Y.card < X.card := Finset.card_lt_card hc.1
      have := ih (n := n - 1) hc.2 (by
        intro Z hZ
        have hpw : (Y :: r').Pairwise (fun X Y => Y ⊂ X) := hc.2.pairwise
        rcases List.mem_cons.1 hZ with rfl | hZ'
        · omega
        · have := (List.pairwise_cons.1 hpw).1 Z hZ'
          have := Finset.card_lt_card this
          omega)
      simp only [List.length_cons] at this ⊢
      omega

theorem chainOK_of {N : Finset ℕ} : ∀ (l : List (Finset ℕ)) (b : Finset ℕ) (s : Bool),
    l.IsChain (fun X Y => Y ⊂ X) → (∀ X ∈ l.head?, X ⊆ b ∧ (s = true → X ⊂ b)) → ChainOK b s l := by
  intro l
  induction l with
  | nil => intro b s _ _; trivial
  | cons X r ih =>
    intro b s hc hh
    obtain ⟨h1, h2⟩ := hh X rfl
    refine ⟨h1, h2, ih X true (List.isChain_cons.1 hc).2 ?_⟩
    intro Y hY
    have := (List.isChain_cons.1 hc).1 Y hY
    exact ⟨this.subset, fun _ => this⟩

theorem chainOK_sub (b : Finset ℕ) (s : Bool) : ∀ (l : List (Finset ℕ)), ChainOK b s l → ∀ X ∈ l, X ⊆ b := by
  intro l
  induction l generalizing b s with
  | nil => intro _ X hX; simp at hX
  | cons Y r ih =>
    intro h X hX
    obtain ⟨h1, h2, h3⟩ := h
    rcases List.mem_cons.1 hX with rfl | hX
    · exact h1
    · exact (ih Y true h3 X hX).trans h1

theorem chainOK_chain (b : Finset ℕ) (s : Bool) : ∀ (l : List (Finset ℕ)), ChainOK b s l →
    l.IsChain (fun X Y => Y ⊂ X) := by
  intro l
  induction l generalizing b s with
  | nil => intro _; exact List.IsChain.nil
  | cons X r ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := h
    cases r with
    | nil => exact List.IsChain.singleton X
    | cons Y r' =>
      obtain ⟨h4, h5, h6⟩ := h3
      exact List.IsChain.cons_cons (h5 rfl) (ih X true ⟨h4, h5, h6⟩)

/-- **`allChains` enumerates exactly the chains described in its docstring.** -/
theorem mem_allChains {S N : Finset ℕ} {chain : List (Finset ℕ)} {M : Finset ℕ} :
    (chain, M) ∈ allChains S N ↔
      (∀ X ∈ chain, N ⊆ X ∧ X ⊆ S) ∧ chain.IsChain (fun X Y => Y ⊂ X) ∧ N ⊆ M ∧ M ⊆ chain.getLastD S := by
  unfold allChains
  rw [chainsGo_iff]
  constructor
  · rintro ⟨ext, rfl, hl, hc, hok, hM, hsub⟩
    have hsubS := chainOK_sub S (!([] : List (Finset ℕ)).isEmpty) _ hok
    refine ⟨fun X hX => ⟨(mem_chainCands.1 (hc X hX)).1, hsubS X hX⟩, chainOK_chain _ _ _ hok,
      (mem_chainCands.1 hM).1, hsub⟩
  · rintro ⟨hX, hch, hNM, hM⟩
    refine ⟨chain, by simp, ?_, ?_, ?_, ?_, hM⟩
    · apply (chain_length_le (n := S.card) hch _).trans (le_refl _)
      intro X hX'
      exact Finset.card_le_card (hX X hX').2
    · intro X hX'
      exact mem_chainCands.2 ⟨(hX X hX').1, (hX X hX').2.trans Finset.subset_union_right⟩
    · apply chainOK_of (N := N) chain S _ hch
      intro X hXh
      have hmem : X ∈ chain := List.mem_of_mem_head? hXh
      exact ⟨(hX X hmem).2, fun h => by simp at h⟩
    · have hMS : M ⊆ S := by
        refine hM.trans ?_
        -- the last element (or `S`) lies inside `S`
        cases hl : chain.getLast? with
        | none =>
          have : chain = [] := List.getLast?_eq_none_iff.1 hl
          subst this; simp
        | some Z =>
          have hZ : Z ∈ chain := List.mem_of_getLast? hl
          rw [List.getLastD_eq_getLast?, hl]; exact (hX Z hZ).2
      exact mem_chainCands.2 ⟨hNM, hMS.trans Finset.subset_union_right⟩

end Lax689794Proofs.Chars

end SourceModule29

-- Lax689794Proofs.Seq.Transport
section SourceModule30

/-!
# Split transport (S1): the sequence-level heart of the introduce transition

`Dom` transports splits in both directions:

* `split_transport_up`: if `y ≺ a` and `a` is split (exactly, or by duplicating one entry), then `y`
  has a split (a `splits` pair of Def. 3.10) whose two parts dominate the two parts of `a`;
* `split_transport_down`: if `τ a ≺ y` and `(d₁, d₂)` is a split of `y`, then `a` has an exact split
  whose typical parts dominate `d₁, d₂`.

Both are corollaries of one *core lemma* (`dom_append_split`): if `s ≺ w₁ ++ w₂` (with `w₁, w₂ ≠ []`)
then `s` itself splits as `s₁, s₂` (`IsSplit`) with `s₁ ≺ w₁`, `s₂ ≺ w₂`.  The core lemma is the cut
of an extension of `s` at an arbitrary index (`ext_split_cases`), which either falls between two
blocks (an exact split) or inside a block (a split with one entry duplicated).

No typicality hypothesis is needed anywhere (the blueprint's `typical y = y` is redundant).
-/

namespace Lax689794Proofs.Seq

/-- `a₁, a₂` is a split of the *exact* sequence `a`: either `a = a₁ ++ a₂` with both parts non-empty
(a cut between two entries), or `a = p ++ x :: q`, `a₁ = p ++ [x]`, `a₂ = x :: q` (a cut *at* an
entry, which is duplicated).  Both parts are non-empty. -/
def IsSplit (a a₁ a₂ : List ℕ) : Prop :=
  (a₁ ≠ [] ∧ a₂ ≠ [] ∧ a = a₁ ++ a₂) ∨ ∃ p x q, a = p ++ x :: q ∧ a₁ = p ++ [x] ∧ a₂ = x :: q

/-! ### Cutting an extension at an arbitrary index -/

/-! ### The core lemma -/

/-! ### Splits and `IsSplit` -/

/-- A split in the sense of `splits` is an `IsSplit`. -/
theorem isSplit_of_mem_splits {y d₁ d₂ : List ℕ} (h : (d₁, d₂) ∈ splits y) : IsSplit y d₁ d₂ := by
  rcases mem_splits.mp h with ⟨f, hf1, hf2, rfl, rfl⟩ | ⟨f, hf1, hf2, rfl, rfl⟩
  · right
    refine ⟨y.take (f - 1), y[f - 1], y.drop f, ?_, ?_, ?_⟩
    · have hd : y.drop (f - 1) = y[f - 1] :: y.drop f := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 2; omega
      conv_lhs => rw [← List.take_append_drop (f - 1) y]
      rw [hd]
    · have := List.take_succ_eq_append_getElem (l := y) (i := f - 1) (by omega)
      rwa [Nat.sub_add_cancel hf1] at this
    · rw [List.drop_eq_getElem_cons (by omega)]
      congr 2; omega
  · left
    refine ⟨?_, ?_, (List.take_append_drop f y).symm⟩
    · intro h0
      have h1 : (y.take f).length = f := by simp; omega
      rw [h0] at h1; simp at h1; omega
    · intro h0
      have h1 : (y.drop f).length = y.length - f := by simp
      rw [h0] at h1; simp at h1; omega

theorem IsSplit.ne_nil_left {a a₁ a₂ : List ℕ} (h : IsSplit a a₁ a₂) : a₁ ≠ [] := by
  rcases h with ⟨h1, -, -⟩ | ⟨p, x, q, -, rfl, -⟩
  · exact h1
  · simp

theorem IsSplit.ne_nil_right {a a₁ a₂ : List ℕ} (h : IsSplit a a₁ a₂) : a₂ ≠ [] := by
  rcases h with ⟨-, h2, -⟩ | ⟨p, x, q, -, -, rfl⟩
  · exact h2
  · simp

/-! ### The two transports -/

end Lax689794Proofs.Seq

end SourceModule30

-- Lax689794Proofs.Chars.IntroPlansMem
section SourceModule31

/-!
# The options of `introPlans`, as inductively described result sets (work package C4, part 3)

`introPlans v N t` enumerates triples `(path, plan, result)`; only the *results* matter for the exact and typical
layers.  Here the set of results is described by recursive propositions in terms of `Seq.splits` (the enumeration by
`Cut`s and `List.range`s is turned into membership in `splits`):

* `WinR v t r c` — `(r, c)` is the replacement subtree and covered vertex set of a region `W` containing the first
  tree node of the run `t` (`winPlans v 0 t`);
* `KidR v ks kids c` — per kid: leave it, or continue into it;
* `WtopR v t r c` — `W` has its topmost node inside the run (`wtopPlans v t`);
* `AttR v N t r` — a new branch hangs at a node of the run (`attachPlans v N t`);
* `IR v N t r` — the results of `introPlans v N t` (inductive family: at the run, or inside a kid).

`mem_introPlans : (∃ path plan, (path, plan, r) ∈ introPlans v N t) ↔ IR v N t r`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## splits, with indices -/

theorem mem_splits_iff {y d1 d2 : List ℕ} : (d1, d2) ∈ splits y ↔
    (∃ f, f < y.length ∧ d1 = y.take (f + 1) ∧ d2 = y.drop f) ∨
    (∃ f, f + 1 < y.length ∧ d1 = y.take (f + 1) ∧ d2 = y.drop (f + 1)) := by
  rw [mem_splits]
  constructor
  · rintro (⟨f, h1, h2, rfl, rfl⟩ | ⟨f, h1, h2, rfl, rfl⟩)
    · left; exact ⟨f - 1, by omega, by congr 1; omega, by congr 1⟩
    · right; exact ⟨f - 1, by omega, by congr 1; omega, by congr 1; omega⟩
  · rintro (⟨f, h1, rfl, rfl⟩ | ⟨f, h1, rfl, rfl⟩)
    · left; exact ⟨f + 1, by omega, by omega, rfl, by congr 1⟩
    · right; exact ⟨f + 1, by omega, by omega, rfl, rfl⟩

/-- Splits of a dropped sequence, in terms of the indices of the whole sequence. -/
theorem mem_splits_drop {y d1 d2 : List ℕ} {lo : ℕ} : (d1, d2) ∈ splits (y.drop lo) ↔
    (∃ f, lo ≤ f ∧ f < y.length ∧ d1 = (y.take (f + 1)).drop lo ∧ d2 = y.drop f) ∨
    (∃ f, lo ≤ f ∧ f + 1 < y.length ∧ d1 = (y.take (f + 1)).drop lo ∧ d2 = y.drop (f + 1)) := by
  rw [mem_splits_iff]
  simp only [List.length_drop]
  constructor
  · rintro (⟨f, h1, rfl, rfl⟩ | ⟨f, h1, rfl, rfl⟩)
    · left
      have e : lo + f + 1 - lo = f + 1 := by omega
      refine ⟨lo + f, by omega, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]
    · right
      have e : lo + f + 1 + 1 - lo = f + 1 + 1 := by omega
      have e' : lo + f + 1 - lo = f + 1 := by omega
      refine ⟨lo + f, by omega, by omega, ?_, ?_⟩
      · rw [List.drop_take, e']
      · rw [List.drop_drop]; congr 1
  · rintro (⟨f, hlo, h1, rfl, rfl⟩ | ⟨f, hlo, h1, rfl, rfl⟩)
    · left
      have e : f + 1 - lo = f - lo + 1 := by omega
      refine ⟨f - lo, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]; congr 1; omega
    · right
      have e : f + 1 - lo = f - lo + 1 := by omega
      refine ⟨f - lo, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]; congr 1; omega

/-! ## the descriptions -/

/-! ## `winPlans` and `kidChoices` -/

theorem foldl_union_cov (S : Finset ℕ) (l : List (Option WPlan × CT × Finset ℕ)) :
    l.foldl (fun a c => a ∪ c.2.2) S = S ∪ l.foldl (fun a c => a ∪ c.2.2) ∅ := by
  induction l generalizing S with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons]
    rw [ih (S ∪ c.2.2), ih (∅ ∪ c.2.2)]
    simp [Finset.union_assoc]

mutual
theorem winPlans_mem_rec (v : ℕ) (lo : ℕ) : ∀ (t : CT) (r : CT) (c : Finset ℕ),
    (∃ w, (w, r, c) ∈ winPlans v lo t) ↔ WinR v (node t.S (t.y.drop lo) t.kids) r c
  | node S y ks, r, c => by
    simp only [CT.S, CT.y, CT.kids, winPlans, List.mem_append, List.mem_map, WinR]
    constructor
    · rintro ⟨w, ((⟨f, hf, h⟩ | ⟨f, hf, h⟩) | ⟨combo, hcombo, h⟩)⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        rw [List.mem_range'_1] at hf
        refine ⟨_, _, ?_, rfl, rfl⟩
        rw [mem_splits_drop]; left; exact ⟨f, hf.1, by omega, rfl, rfl⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        rw [List.mem_range'_1] at hf
        refine ⟨_, _, ?_, rfl, rfl⟩
        rw [mem_splits_drop]; right; exact ⟨f, hf.1, by omega, rfl, rfl⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact ⟨combo.map (·.2.1), combo.foldl (fun a c => a ∪ c.2.2) ∅,
          (kidChoices_mem_rec v ks _ _).1 ⟨combo, hcombo, rfl, rfl⟩, rfl, foldl_union_cov _ _⟩
    · rintro (⟨d1, d2, hd, rfl, rfl⟩ | ⟨kids, cv, hk, rfl, rfl⟩)
      · rw [mem_splits_drop] at hd
        rcases hd with ⟨f, hlo, hf, rfl, rfl⟩ | ⟨f, hlo, hf, rfl, rfl⟩
        · exact ⟨_, Or.inl (Or.inl ⟨f, List.mem_range'_1.2 ⟨hlo, by omega⟩, rfl⟩)⟩
        · exact ⟨_, Or.inl (Or.inr ⟨f, List.mem_range'_1.2 ⟨hlo, by omega⟩, rfl⟩)⟩
      · obtain ⟨combo, hcombo, rfl, rfl⟩ := (kidChoices_mem_rec v ks kids cv).2 hk
        exact ⟨_, Or.inr ⟨combo, hcombo, by rw [foldl_union_cov]⟩⟩
theorem kidChoices_mem_rec (v : ℕ) : ∀ (ks : List CT) (kids : List CT) (cv : Finset ℕ),
    (∃ combo ∈ kidChoices v ks, combo.map (·.2.1) = kids ∧ combo.foldl (fun a c => a ∪ c.2.2) ∅ = cv) ↔
      KidR v ks kids cv
  | [], kids, cv => by
    simp only [kidChoices, List.mem_singleton, KidR]
    constructor
    · rintro ⟨combo, rfl, rfl, rfl⟩; simp
    · rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, rfl, rfl⟩
  | k :: ks, kids, cv => by
    simp only [kidChoices, List.mem_flatMap, List.mem_map, KidR]
    constructor
    · rintro ⟨combo, ⟨o, ho, combo', hcombo', rfl⟩, rfl, rfl⟩
      have hrec := (kidChoices_mem_rec v ks (combo'.map (·.2.1)) (combo'.foldl (fun a c => a ∪ c.2.2) ∅)).1
        ⟨combo', hcombo', rfl, rfl⟩
      refine ⟨o.2.1, combo'.map (·.2.1), o.2.2, combo'.foldl (fun a c => a ∪ c.2.2) ∅, rfl, ?_, ?_, hrec⟩
      · simp only [List.foldl_cons]
        rw [foldl_union_cov]; simp
      · rcases List.mem_cons.1 ho with rfl | ho2
        · left; exact ⟨rfl, rfl⟩
        · right
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho2
          have := (winPlans_mem_rec v 0 k p.2.1 p.2.2).1 ⟨p.1, hp⟩
          cases k with
          | node Sk yk kk => exact this
    · rintro ⟨k', kids', c1, c2, rfl, rfl, hk, hrec⟩
      obtain ⟨combo', hcombo', rfl, rfl⟩ := (kidChoices_mem_rec v ks kids' c2).2 hrec
      rcases hk with ⟨hk1, rfl⟩ | hw
      · subst hk1
        refine ⟨(none, k', ∅) :: combo', ⟨(none, k', ∅), by simp, combo', hcombo', rfl⟩, rfl, ?_⟩
        simp only [List.foldl_cons]
        rw [foldl_union_cov]; simp
      · obtain ⟨w, hw'⟩ := (winPlans_mem_rec v 0 k k' c1).2 (by cases k with | node Sk yk kk => exact hw)
        refine ⟨(some w, k', c1) :: combo', ⟨(some w, k', c1), ?_, combo', hcombo', rfl⟩, rfl, ?_⟩
        · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨(w, k', c1), hw', rfl⟩)
        · simp only [List.foldl_cons]
          rw [foldl_union_cov]; simp
end

theorem winPlans_mem_pair : (type_of% @winPlans_mem_rec) ∧ (type_of% @kidChoices_mem_rec) :=
  ⟨@winPlans_mem_rec, @kidChoices_mem_rec⟩

theorem winPlans_mem : type_of% @winPlans_mem_rec := winPlans_mem_pair.1

/-! ## `wtopPlans` and `attachPlans` -/

theorem winPlans_mem0 (v : ℕ) (k : CT) (r : CT) (c : Finset ℕ) :
    (∃ w, (w, r, c) ∈ winPlans v 0 k) ↔ WinR v k r c := by
  rw [winPlans_mem]
  cases k with
  | node Sk yk kk => exact Iff.rfl

theorem wtopPlans_mem (v : ℕ) (t : CT) (r : CT) (c : Finset ℕ) :
    (∃ p, (p, r, c) ∈ wtopPlans v t) ↔ WtopR v t r c := by
  cases t with
  | node S y ks =>
    simp only [wtopPlans, WtopR, List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨pl, ((⟨⟨w, r0, c0⟩, hp, h⟩ | ⟨f, hf, ⟨w, r0, c0⟩, hp, h⟩) | ⟨f, hf, ⟨w, r0, c0⟩, hp, h⟩)⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact (winPlans_mem0 v (node S y ks) r0 c0).1 ⟨w, hp⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        refine ⟨_, _, r0, ?_, (winPlans_mem v f (node S y ks) r0 c0).1 ⟨w, hp⟩, rfl⟩
        rw [mem_splits_iff]; left; exact ⟨f, List.mem_range.1 hf, rfl, rfl⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        refine ⟨_, _, r0, ?_, (winPlans_mem v (f + 1) (node S y ks) r0 c0).1 ⟨w, hp⟩, rfl⟩
        have := List.mem_range.1 hf
        rw [mem_splits_iff]; right; exact ⟨f, by omega, rfl, rfl⟩
    · rintro (hw | ⟨d1, d2, X, hd, hw, rfl⟩)
      · obtain ⟨w, hp⟩ := (winPlans_mem0 v (node S y ks) r c).2 hw
        exact ⟨_, Or.inl (Or.inl ⟨(w, r, c), hp, rfl⟩)⟩
      · rw [mem_splits_iff] at hd
        rcases hd with ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
        · obtain ⟨w, hp⟩ := (winPlans_mem v f (node S y ks) X c).2 hw
          exact ⟨_, Or.inl (Or.inr ⟨f, List.mem_range.2 hf, (w, X, c), hp, rfl⟩)⟩
        · obtain ⟨w, hp⟩ := (winPlans_mem v (f + 1) (node S y ks) X c).2 hw
          exact ⟨_, Or.inr ⟨f, List.mem_range.2 (by omega), (w, X, c), hp, rfl⟩⟩

theorem attachPlans_mem (v : ℕ) (N : Finset ℕ) (t : CT) (r : CT) :
    (∃ p, (p, r) ∈ attachPlans v N t) ↔ AttR v N t r := by
  cases t with
  | node S y ks =>
    simp only [attachPlans, AttR, List.mem_flatMap, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨pl, ⟨chain, M⟩, hcm, ((h | ⟨f, hf, h⟩) | ⟨f, hf, h⟩)⟩
      · refine ⟨chain, M, hcm, Or.inl ?_⟩
        simp only [Prod.mk.injEq] at h
        exact h.2
      · refine ⟨chain, M, hcm, Or.inr ⟨y.take (f + 1), y.drop f, ?_, ?_⟩⟩
        · rw [mem_splits_iff]; left; exact ⟨f, List.mem_range.1 hf, rfl, rfl⟩
        · simp only [Prod.mk.injEq] at h
          exact h.2.symm
      · refine ⟨chain, M, hcm, Or.inr ⟨y.take (f + 1), y.drop (f + 1), ?_, ?_⟩⟩
        · have := List.mem_range.1 hf
          rw [mem_splits_iff]; right; exact ⟨f, by omega, rfl, rfl⟩
        · simp only [Prod.mk.injEq] at h
          exact h.2.symm
    · rintro ⟨chain, M, hcm, (rfl | ⟨d1, d2, hd, rfl⟩)⟩
      · exact ⟨_, (chain, M), hcm, Or.inl (Or.inl rfl)⟩
      · rw [mem_splits_iff] at hd
        rcases hd with ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
        · exact ⟨_, (chain, M), hcm, Or.inl (Or.inr ⟨f, List.mem_range.2 hf, rfl⟩)⟩
        · exact ⟨_, (chain, M), hcm, Or.inr ⟨f, List.mem_range.2 (by omega), rfl⟩⟩

/-! ## `introPlans` -/

end Lax689794Proofs.Chars

end SourceModule31

-- Lax689794Proofs.Chars.IntroSetup
section SourceModule33

/-! ### `Lax689794Proofs.Chars.IntroNorm` -/

/-!
# Normal-form algebra for the introduce case (work package C4, part 5)

* `normF_merge` — the merge law: an already normalised run merged into a parent of the same label;
* `align` — comparison of two normal-form computations whose kid lists are permutations of each other
  (`normF_perm` with the keys of the target distinct, then `normF_mono`);
* `Nested σ p` — every label lies inside its parent's, the root inside `σ` ("junk"); it is exactly
  `keep σ (norm p) = false`, and such a tree normalises to a single leaf run.
-/

/-! ## the merge law -/

/-! ## comparison of normal-form computations up to a permutation of the kids -/

/-! ## junk: nested run trees -/

/-! ## non-empty run sequences survive `norm` -/

/-! ### `Lax689794Proofs.Chars.IntroFT` -/

/-!
# Flagged profile trees (work package C4, part 6)

The introduction of a vertex `v` changes a decomposition `t` (of `G[U ∪ {v}]`) only at the region `W` of the nodes whose
bag contains `v`: `t.restrict U` and `t` have the same tree.  A *flagged profile tree* `FT.node S e w ks` records, per
node, the label `S = X ∩ B`, the size `e = |X ∩ U|` (of the restriction) and the flag `w = [v ∈ X]`; then

* `uT P` — the profile of the restriction (label `S`, size `e`): the source `a := norm (uT P)`;
* `fT v P` — the profile of the full tree (label `S ∪ {v}` and size `e + 1` on the flagged nodes): the target
  `T := norm (fT v P)`.

`FOk v P` (well-formedness): `v ∉ S` and `|S| ≤ e` at every node, and the flags form a connected region (a flagged
node has only flagged occupied kids; an unflagged node has at most one occupied kid).

Facts (prune / flag correspondences, all consequences of `keep σ (norm p) = false ↔ Nested σ p`):
* below a flagged node, `Nested (insert v σ) (fT v K) ↔ Nested σ (uT K)` (`keep_flag`);
* an occupied subtree below an unflagged parent is never pruned (`keep_occ`).
-/

/-! ## unflagged trees -/

/-! ## labels and vertices -/

/-! ## flag correspondences -/

/-! ### `Lax689794Proofs.Chars.IntroJunk` -/

section

/-!
# Case (b): the region `W` lies in a junk subtree (work package C4, part 7)

`junk_branch`: if the occupied subtree `K` is junk below a run labelled `σ` (`Nested σ (uT K)`), then `norm (fT v K)` is
a branch of strictly nested labels ending in the leaf `S_w ∪ {v}` — dominating the plan's branch `pathSubtree v chain M`
for some `(chain, M) ∈ allChains σ N`.  (The plan's runs carry the sizes of their *labels*, the real ones are larger.)
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## sequences dominating a singleton -/

/-! ## induction principle for `FT` -/


theorem pathSubtree_nil (v : ℕ) (M : Finset ℕ) : pathSubtree v [] M = CT.node (insert v M) [M.card + 1] [] := rfl

theorem pathSubtree_cons (v : ℕ) (X : Finset ℕ) (r : List (Finset ℕ)) (M : Finset ℕ) :
    pathSubtree v (X :: r) M = CT.node X [X.card] [pathSubtree v r M] := rfl

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.IntroPrefix` -/

/-!
# Prefixing a run with an exact chain (work package C4, part 8)

If the run `k = node S yk kk` has the same label as its (single non-junk) parent node of size `s`, the normal form
merges them into one run whose sequence is `typical (s ++ yk)`.  The options of `k`, and the options that end exactly at
the junction, lift *syntactically* to the options of the *exact* run `k' = node S (s ++ yk) kk` (cut indices shift by
`|s|`); `IR_mono` then moves them to the typical run.

* `winR_prefix`   — parent flagged, `W` continues into `k`  (`r ↦ preC (plus1 s) r`);
* `winR_end`      — parent flagged, `W` ends at the junction;
* `wtopR_wrap`    — parent unflagged, `W` starts at the root of `k`  (`r ↦ node S s [r]`);
* `IR_prefix`     — parent unflagged, any option of `k`;
* `attR_junction` — parent unflagged, a new branch hangs at the parent node.
-/

/-! ### `Lax689794Proofs.Chars.IntroSetup` -/

/-!
# Set-up for the main induction of `char_intro_dom` (work package C4, part 9)

The source `a = norm (uT P)` and the target `T = norm (fT v P)` of a flagged profile tree `P = node S e w ks` are both
`normF` of a list of kids obtained from the kept kids; on the source side the kept kids are sorted by key
(`order`).  Shapes of `a`: *non-merge* (`node S [e] (order.map gA)`) or *merge* (a single kept kid with the same label).
-/

/-! ## comparing normal forms up to a permutation -/

end SourceModule33

-- Lax689794Proofs.Chars.TablesJoin
section SourceModule43

/-!
# `joinC` preserves well-formedness (work package C6a, part 1)

`joinC_wf : Wf B kmax a → Wf B kmax b → c ∈ joinC kmax a b → Wf B kmax c`.

The shape of a join option is the shape of `a` (labels, vertex sets, leaf-ness are unchanged; only the run sequences
change), so `Good`/`Conn` transport along the relation `JR`; the run sequences are `τ` of ring sums minus `|S|`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## ring sums -/

/-! ## the shape relation -/

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h t, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, h⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_right t b hb
      exact ⟨a, by simp [ha], hr⟩

theorem forall₂_pairwise {α β : Type} {R : α → β → Prop} {P : α → α → Prop} {P' : β → β → Prop}
    (hR : ∀ a b a' b', R a a' → R b b' → P a b → P' a' b') :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → l.Pairwise P → l'.Pairwise P'
  | _, _, .nil, _ => List.Pairwise.nil
  | _, _, .cons (a := a) (b := a') h t, hp => by
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun y' hy' => ?_, forall₂_pairwise hR t hp.2⟩
    obtain ⟨y, hy, hry⟩ := forall₂_mem_right t y' hy'
    exact hR _ _ _ _ h hry (hp.1 y hy)

/-! ## the main induction -/

end CT

end Lax689794Proofs.Chars

end SourceModule43

-- Lax689794Proofs.Size.Tables
section SourceModule63

/-! ### `Lax689794Proofs.Chars.TablesIntroA` -/

section

/-!
# `introC` preserves well-formedness (work package C6a, part 2): the region results

`WinR`/`KidR` results (the replacement subtrees of a region `W`) are `Loc`, connected, and add exactly the new vertex
`v` to the vertex set (`winR_aux`, `kidR_aux`).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- `k'` is `k` or a version of `k` with `v` added (label between `k.S` and `insert v k.S`). -/
def KR (v : ℕ) (k k' : CT) : Prop :=
  k' = k ∨ (verts k' = insert v (verts k) ∧ k.S ⊆ k'.S ∧ k'.S ⊆ insert v k.S)

theorem mem_verts_of_KR {v : ℕ} {k k' : CT} (h : KR v k k') {u : ℕ} (hu : u ∈ verts k') : u = v ∨ u ∈ verts k := by
  rcases h with rfl | ⟨h, -, -⟩
  · exact Or.inr hu
  · rw [h, Finset.mem_insert] at hu; exact hu

theorem verts_sub_of_KR {v : ℕ} {k k' : CT} (h : KR v k k') : verts k ⊆ verts k' := by
  rcases h with rfl | ⟨h, -, -⟩
  · exact fun _ h => h
  · rw [h]; exact Finset.subset_insert _ _

/-! ## `Loc` is monotone in the boundary -/

mutual
theorem loc_mono {B B' : Finset ℕ} (hB : B ⊆ B') : ∀ q : CT, Loc B q → Loc B' q
  | node S y ks, h => ⟨h.1.trans hB, h.2.1, h.2.2.1, h.2.2.2.1, locL_mono hB ks h.2.2.2.2⟩
theorem locL_mono {B B' : Finset ℕ} (hB : B ⊆ B') : ∀ ks : List CT, LocL B ks → LocL B' ks
  | [], _ => trivial
  | k :: ks, h => ⟨loc_mono hB k h.1, locL_mono hB ks h.2⟩
end

/-! ## splits -/

theorem splits_props {y d1 d2 : List ℕ} {s : ℕ} (hy : typical y = y) (hs : ∀ e ∈ y, s ≤ e)
    (h : (d1, d2) ∈ splits y) :
    typical d1 = d1 ∧ d1 ≠ [] ∧ (∀ e ∈ d1, s ≤ e) ∧ typical d2 = d2 ∧ d2 ≠ [] ∧ (∀ e ∈ d2, s ≤ e) := by
  have hnf : NF y := by rw [← hy]; exact nf_typical y
  have hsp := mem_splits.1 h
  obtain ⟨n1, n2⟩ := nf_of_split hnf hsp
  have hi := isSplit_of_mem_splits h
  refine ⟨typical_of_nf n1, IsSplit.ne_nil_left hi, ?_, typical_of_nf n2, IsSplit.ne_nil_right hi, ?_⟩
  · intro e he
    rcases hsp with ⟨f, -, -, rfl, rfl⟩ | ⟨f, -, -, rfl, rfl⟩ <;> exact hs e (List.mem_of_mem_take he)
  · intro e he
    rcases hsp with ⟨f, -, -, rfl, rfl⟩ | ⟨f, -, -, rfl, rfl⟩ <;> exact hs e (List.mem_of_mem_drop he)

theorem plus1_props {d : List ℕ} {s : ℕ} (h1 : typical d = d) (h2 : d ≠ []) (h3 : ∀ e ∈ d, s ≤ e) :
    typical (plus1 d) = plus1 d ∧ plus1 d ≠ [] ∧ (∀ e ∈ plus1 d, s + 1 ≤ e) := by
  refine ⟨?_, by simpa [plus1] using h2, ?_⟩
  · unfold plus1; rw [typical_map_add, h1]
  · intro e he
    unfold plus1 at he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have := h3 x hx; omega

theorem vertsL_KR {v : ℕ} {ks kids : List CT} (h : List.Forall₂ (KR v) ks kids) :
    (∀ u, u ∈ vertsL kids → u = v ∨ u ∈ vertsL ks) ∧ (∀ u, u ∈ vertsL ks → u ∈ vertsL kids) := by
  induction h with
  | nil => simp [vertsL]
  | cons hr _ ih =>
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · rw [vertsL, Finset.mem_union] at hu ⊢
      rcases hu with hu | hu
      · rcases mem_verts_of_KR hr hu with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases ih.1 u hu with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · rw [vertsL, Finset.mem_union] at hu ⊢
      rcases hu with hu | hu
      · exact Or.inl (verts_sub_of_KR hr hu)
      · exact Or.inr (ih.2 u hu)

/-! ## the region results -/

mutual
theorem winR_aux_rec (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) : ∀ (t r : CT) (c : Finset ℕ), WinR v t r c →
    Loc B t → Conn t → v ∉ verts t →
    Loc (insert v B) r ∧ Conn r ∧ (∀ u, u ∈ verts r ↔ u = v ∨ u ∈ verts t) ∧ r.S = insert v t.S
  | node S y ks, r, c, hw, hl, hc, hv => by
    obtain ⟨hlS, hty, hyne, hyge, hlks⟩ := hl
    have hvS : v ∉ S := fun h => hvB (hlS h)
    have hvks : v ∉ vertsL ks := fun h => hv (CT.mem_verts.2 (Or.inr (CT.mem_vertsL.1 h)))
    have hcard : (insert v S).card = S.card + 1 := Finset.card_insert_of_notMem hvS
    rw [WinR] at hw
    rcases hw with ⟨d1, d2, hsp, rfl, rfl⟩ | ⟨kids, cv, hk, rfl, rfl⟩
    · obtain ⟨t1, n1, e1, t2, n2, e2⟩ := splits_props hty hyge hsp
      obtain ⟨p1, p2, p3⟩ := plus1_props t1 n1 e1
      refine ⟨⟨Finset.insert_subset_insert v hlS, p1, p2, fun e he => by have := p3 e he; omega,
        ⟨hlS.trans (Finset.subset_insert _ _), t2, n2, e2, locL_mono (Finset.subset_insert _ _) ks hlks⟩, trivial⟩,
        ⟨⟨hc, trivial⟩, ?_, by simp⟩, ?_, rfl⟩
      · intro k hk u hu huk
        rw [List.mem_singleton] at hk; subst hk
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · exact absurd huk hv
        · exact hu
      · intro u
        simp only [verts, vertsL, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
        tauto
    · obtain ⟨hkl, hkc, hkR, hkv⟩ := kidR_aux_rec v B hvB ks kids cv hk hlks hc.1 hvks
      have hp1 := plus1_props hty hyne hyge
      refine ⟨⟨Finset.insert_subset_insert v hlS, hp1.1, hp1.2.1, fun e he => by have := hp1.2.2 e he; omega, hkl⟩,
        ⟨hkc, ?_, ?_⟩, ?_, rfl⟩
      · intro k' hk' u hu hu'
        obtain ⟨k, hk0, hr⟩ := forall₂_mem_right hkR k' hk'
        rw [Finset.mem_insert] at hu
        rcases mem_verts_of_KR hr hu' with rfl | hu2
        · exact hkv k' hk' hu'
        · rcases hu with rfl | hu
          · exact hkv k' hk' hu'
          · have hh := hc.2.1 k hk0 u hu hu2
            rcases hr with rfl | ⟨-, h1, -⟩
            · exact hh
            · exact h1 hh
      · refine forall₂_pairwise (P := fun a b => ∀ u, u ∈ verts a → u ∈ verts b → u ∈ S) ?_ hkR hc.2.2
        intro a b a' b' ha hb hab u h1 h2
        rcases mem_verts_of_KR ha h1 with rfl | h1
        · exact Finset.mem_insert_self _ _
        · rcases mem_verts_of_KR hb h2 with rfl | h2
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hab u h1 h2)
      · intro u
        rw [verts, verts, Finset.mem_union, Finset.mem_union, Finset.mem_insert]
        obtain ⟨h1, h2⟩ := vertsL_KR hkR
        have a1 := h1 u
        have a2 := h2 u
        tauto
theorem kidR_aux_rec (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) : ∀ (ks kids : List CT) (c : Finset ℕ), KidR v ks kids c →
    LocL B ks → ConnL ks → v ∉ vertsL ks →
    LocL (insert v B) kids ∧ ConnL kids ∧ List.Forall₂ (KR v) ks kids ∧ (∀ k' ∈ kids, v ∈ verts k' → v ∈ k'.S)
  | [], kids, c, hk, _, _, _ => by
    rw [KidR] at hk
    obtain ⟨rfl, -⟩ := hk
    exact ⟨trivial, trivial, List.Forall₂.nil, by simp⟩
  | k :: ks, kids, c, hk, hl, hc, hv => by
    rw [KidR] at hk
    obtain ⟨k', kids', c1, c2, rfl, -, hk1, hk2⟩ := hk
    have hvk : v ∉ verts k := fun h => hv (by rw [vertsL]; exact Finset.mem_union_left _ h)
    have hvks : v ∉ vertsL ks := fun h => hv (by rw [vertsL]; exact Finset.mem_union_right _ h)
    obtain ⟨l2, c2', r2, s2⟩ := kidR_aux_rec v B hvB ks kids' c2 hk2 hl.2 hc.2 hvks
    rcases hk1 with ⟨rfl, -⟩ | hw
    · refine ⟨⟨loc_mono (Finset.subset_insert _ _) _ hl.1, l2⟩, ⟨hc.1, c2'⟩, List.Forall₂.cons (Or.inl rfl) r2, ?_⟩
      intro q hq hvq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact absurd hvq hvk
      · exact s2 q hq hvq
    · obtain ⟨l1, c1', v1, s1⟩ := winR_aux_rec v B hvB k k' c1 hw hl.1 hc.1 hvk
      refine ⟨⟨l1, l2⟩, ⟨c1', c2'⟩, List.Forall₂.cons (Or.inr ⟨?_, ?_, ?_⟩) r2, ?_⟩
      · ext u; rw [Finset.mem_insert]; exact v1 u
      · rw [s1]; exact Finset.subset_insert _ _
      · rw [s1]
      · intro q hq hvq
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [s1]; exact Finset.mem_insert_self _ _
        · exact s2 q hq hvq
end

theorem winR_aux_pair : (type_of% @winR_aux_rec) ∧ (type_of% @kidR_aux_rec) :=
  ⟨@winR_aux_rec, @kidR_aux_rec⟩

theorem winR_aux : type_of% @winR_aux_rec := winR_aux_pair.1

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.TablesIntroB` -/

section

/-!
# `introC` preserves well-formedness (part 3): new branches, top plans, and the whole of `IR`
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem chain_sub {X : Finset ℕ} : ∀ {rest : List (Finset ℕ)}, (X :: rest).IsChain (fun X Y => Y ⊂ X) →
    ∀ Y ∈ rest, Y ⊆ X := by
  intro rest
  induction rest generalizing X with
  | nil => intro _ Y hY; simp at hY
  | cons Z rest ih =>
    intro h Y hY
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hY with rfl | hY
    · exact h.1.subset
    · exact (ih h.2 Y hY).trans h.1.subset

theorem ps_aux (v : ℕ) (B M : Finset ℕ) : ∀ (chain : List (Finset ℕ)) (σ : Finset ℕ),
    (∀ X ∈ chain, X ⊆ σ) → chain.IsChain (fun X Y => Y ⊂ X) → M ⊆ chain.getLastD σ → v ∉ σ → σ ⊆ B →
    Loc (insert v B) (pathSubtree v chain M) ∧ Conn (pathSubtree v chain M) ∧
      verts (pathSubtree v chain M) ⊆ insert v (pathSubtree v chain M).S ∧
      (pathSubtree v chain M).S ⊆ insert v σ ∧ v ∈ verts (pathSubtree v chain M)
  | [], σ, hX, hch, hM, hvσ, hσB => by
    rw [pathSubtree_nil]
    have hMσ : M ⊆ σ := by simpa using hM
    refine ⟨⟨Finset.insert_subset_insert v (hMσ.trans hσB), typical_singleton _, by simp, ?_, trivial⟩, ⟨trivial, by simp, by simp⟩, ?_, ?_, ?_⟩
    · intro e he; simp at he; subst he; exact Finset.card_insert_le _ _
    · intro u hu
      simp only [verts, vertsL, Finset.union_empty] at hu
      show u ∈ insert v (insert v M)
      exact Finset.mem_insert_of_mem hu
    · show insert v M ⊆ insert v σ
      exact Finset.insert_subset_insert v hMσ
    · simp [verts, vertsL]
  | X :: rest, σ, hX, hch, hM, hvσ, hσB => by
    rw [pathSubtree_cons]
    have hXσ : X ⊆ σ := hX X (by simp)
    have hrest : ∀ Y ∈ rest, Y ⊆ X := chain_sub hch
    have hch' : rest.IsChain (fun X Y => Y ⊂ X) := by
      cases rest with
      | nil => exact List.IsChain.nil
      | cons Y r => exact (List.isChain_cons_cons.1 hch).2
    have hM' : M ⊆ rest.getLastD X := by rwa [List.getLastD_cons] at hM
    obtain ⟨l, c, hv1, hs, hvv⟩ := ps_aux v B M rest X hrest hch' hM' (fun h => hvσ (hXσ h)) (hXσ.trans hσB)
    refine ⟨⟨(hXσ.trans hσB).trans (Finset.subset_insert v B), typical_singleton _, by simp, ?_, l, trivial⟩,
      ⟨⟨c, trivial⟩, ?_, by simp⟩, ?_, ?_, ?_⟩
    · intro e he; simp at he; omega
    · intro k hk u hu huk
      rw [List.mem_singleton] at hk; subst hk
      rcases Finset.mem_insert.1 (hv1 huk) with rfl | h
      · exact absurd (hXσ hu) hvσ
      · exact h
    · intro u hu
      simp only [verts, vertsL, Finset.union_empty, Finset.mem_union] at hu
      show u ∈ insert v X
      rcases hu with hu | hu
      · exact Finset.mem_insert_of_mem hu
      · rcases Finset.mem_insert.1 (hv1 hu) with rfl | h
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.1 (hs h) with rfl | h'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem h'
    · exact hXσ.trans (Finset.subset_insert _ _)
    · exact mem_verts.2 (Or.inr ⟨_, List.mem_singleton_self _, hvv⟩)

theorem wtopR_aux (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) {t r : CT} {c : Finset ℕ} (hw : WtopR v t r c)
    (hl : Loc B t) (hc : Conn t) (hv : v ∉ verts t) :
    Loc (insert v B) r ∧ Conn r ∧ (∀ u, u ∈ verts r ↔ u = v ∨ u ∈ verts t) ∧ t.S ⊆ r.S ∧ r.S ⊆ insert v t.S := by
  cases t with
  | node S y ks =>
    rw [WtopR] at hw
    rcases hw with hw | ⟨d1, d2, X, hsp, hX, rfl⟩
    · obtain ⟨a1, a2, a3, a4⟩ := winR_aux v B hvB _ r c hw hl hc hv
      exact ⟨a1, a2, a3, by rw [a4]; exact Finset.subset_insert _ _, by rw [a4]⟩
    · obtain ⟨hlS, hty, hyne, hyge, hlks⟩ := hl
      obtain ⟨t1, n1, e1, t2, n2, e2⟩ := splits_props hty hyge hsp
      obtain ⟨lX, cX, vX, sX⟩ := winR_aux v B hvB (node S d2 ks) X c hX ⟨hlS, t2, n2, e2, hlks⟩ hc hv
      refine ⟨⟨hlS.trans (Finset.subset_insert _ _), t1, n1, e1, lX, trivial⟩, ⟨⟨cX, trivial⟩, ?_, by simp⟩, ?_,
        Finset.Subset.refl _, Finset.subset_insert _ _⟩
      · intro k hk u hu huk
        rw [List.mem_singleton] at hk; subst hk
        rw [sX]; exact Finset.mem_insert_of_mem hu
      · intro u
        have := vX u
        simp only [verts, vertsL, Finset.union_empty, Finset.mem_union] at this ⊢
        tauto

theorem attR_aux (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) (N : Finset ℕ) {t r : CT} (hw : AttR v N t r)
    (hl : Loc B t) (hc : Conn t) (hv : v ∉ verts t) :
    Loc (insert v B) r ∧ Conn r ∧ (∀ u, u ∈ verts r ↔ u = v ∨ u ∈ verts t) ∧ t.S ⊆ r.S ∧ r.S ⊆ insert v t.S := by
  cases t with
  | node S y ks =>
    rw [AttR] at hw
    obtain ⟨chain, M, hcm, hr⟩ := hw
    obtain ⟨hlS, hty, hyne, hyge, hlks⟩ := hl
    obtain ⟨hX, hch, hNM, hM⟩ := mem_allChains.1 hcm
    have hvS : v ∉ S := fun h => hvB (hlS h)
    obtain ⟨lbr, cbr, hbrv, hbrS, hvbr⟩ := ps_aux v B M chain S (fun X h => (hX X h).2) hch hM hvS hlS
    set br := pathSubtree v chain M with hbr
    have hcS : KidsConn S ks := hc
    have hvks : ∀ k ∈ ks, v ∉ verts k := fun k hk h => hv (mem_verts.2 (Or.inr ⟨k, hk, h⟩))
    have hbr1 : ∀ u ∈ S, u ∈ verts br → u ∈ br.S := by
      intro u hu hub
      rcases Finset.mem_insert.1 (hbrv hub) with rfl | h
      · exact absurd hu hvS
      · exact h
    have hbr2 : ∀ k ∈ ks, ∀ u, u ∈ verts k → u ∈ verts br → u ∈ S := by
      intro k hk u huk hub
      rcases Finset.mem_insert.1 (hbrv hub) with rfl | h
      · exact absurd huk (hvks k hk)
      · rcases Finset.mem_insert.1 (hbrS h) with rfl | h'
        · exact absurd huk (hvks k hk)
        · exact h'
    have hlks' : ∀ k ∈ ks, Loc (insert v B) k := fun k hk =>
      loc_mono (Finset.subset_insert _ _) k (LocL_iff.1 hlks k hk)
    rcases hr with rfl | ⟨d1, d2, hsp, rfl⟩
    · refine ⟨⟨hlS.trans (Finset.subset_insert _ _), hty, hyne, hyge, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
        Finset.Subset.refl _, Finset.subset_insert _ _⟩
      · rw [LocL_iff]
        intro k hk
        rcases List.mem_append.1 hk with hk | hk
        · exact hlks' k hk
        · rw [List.mem_singleton] at hk; subst hk; exact lbr
      · rw [ConnL_iff]
        intro k hk
        rcases List.mem_append.1 hk with hk | hk
        · exact (ConnL_iff.1 hcS.1) k hk
        · rw [List.mem_singleton] at hk; subst hk; exact cbr
      · intro k hk u hu huk
        rcases List.mem_append.1 hk with hk | hk
        · exact hcS.2.1 k hk u hu huk
        · rw [List.mem_singleton] at hk; subst hk; exact hbr1 u hu huk
      · rw [List.pairwise_append]
        refine ⟨hcS.2.2, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb u hua hub
        rw [List.mem_singleton] at hb; subst hb
        exact hbr2 a ha u hua hub
      · intro u
        rw [mem_verts, mem_verts]
        constructor
        · rintro (h | ⟨k, hk, huk⟩)
          · exact Or.inr (Or.inl h)
          · rcases List.mem_append.1 hk with hk | hk
            · exact Or.inr (Or.inr ⟨k, hk, huk⟩)
            · rw [List.mem_singleton] at hk; subst hk
              rcases Finset.mem_insert.1 (hbrv huk) with rfl | h
              · exact Or.inl rfl
              · rcases Finset.mem_insert.1 (hbrS h) with rfl | h'
                · exact Or.inl rfl
                · exact Or.inr (Or.inl h')
        · rintro (rfl | h | ⟨k, hk, huk⟩)
          · exact Or.inr ⟨br, List.mem_append_right _ (List.mem_singleton_self _), hvbr⟩
          · exact Or.inl h
          · exact Or.inr ⟨k, List.mem_append_left _ hk, huk⟩
    · obtain ⟨t1, n1, e1, t2, n2, e2⟩ := splits_props hty hyge hsp
      have hk2 : Loc (insert v B) (node S d2 ks) := ⟨hlS.trans (Finset.subset_insert _ _), t2, n2, e2,
        locL_mono (Finset.subset_insert _ _) ks hlks⟩
      refine ⟨⟨hlS.trans (Finset.subset_insert _ _), t1, n1, e1, lbr, hk2, trivial⟩,
        ⟨⟨cbr, hc, trivial⟩, ?_, ?_⟩, ?_, Finset.Subset.refl _, Finset.subset_insert _ _⟩
      · intro k hk u hu huk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact hbr1 u hu huk
        · rw [List.mem_singleton] at hk; subst hk
          exact hu
      · rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_singleton _ _⟩
        intro b hb u hub hub2
        rw [List.mem_singleton] at hb; subst hb
        rcases Finset.mem_insert.1 (hbrv hub) with rfl | h
        · exact absurd hub2 hv
        · rcases Finset.mem_insert.1 (hbrS h) with rfl | h'
          · exact absurd hub2 hv
          · exact h'
      · intro u
        simp only [verts, vertsL, Finset.union_empty, Finset.mem_union]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inr (Or.inl h)
          · rcases Finset.mem_insert.1 (hbrv h) with rfl | h
            · exact Or.inl rfl
            · rcases Finset.mem_insert.1 (hbrS h) with rfl | h'
              · exact Or.inl rfl
              · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (rfl | h | h)
          · exact Or.inr (Or.inl hvbr)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))

theorem verified_ir_aux (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) (N : Finset ℕ) {t r : CT} (h : IR v N t r) :
    Loc B t → Conn t → v ∉ verts t →
    Loc (insert v B) r ∧ Conn r ∧ (∀ u, u ∈ verts r ↔ u = v ∨ u ∈ verts t) ∧ t.S ⊆ r.S ∧ r.S ⊆ insert v t.S := by
  induction h with
  | top hw _ => intro hl hc hv; exact wtopR_aux v B hvB hw hl hc hv
  | att _ hw => intro hl hc hv; exact attR_aux v B hvB N hw hl hc hv
  | @kid S y pre k post r' hir ih =>
    intro hl hc hv
    obtain ⟨hlS, hty, hyne, hyge, hlks⟩ := hl
    have hcS : KidsConn S (pre ++ k :: post) := hc
    have hvS : v ∉ S := fun h => hvB (hlS h)
    have hvks : ∀ q ∈ pre ++ k :: post, v ∉ verts q := fun q hq h => hv (mem_verts.2 (Or.inr ⟨q, hq, h⟩))
    have hlk : Loc B k := LocL_iff.1 hlks k (by simp)
    have hck : Conn k := ConnL_iff.1 hcS.1 k (by simp)
    obtain ⟨lr, cr, vr, s1, s2⟩ := ih hlk hck (hvks k (by simp))
    have hlks' : ∀ q ∈ pre ++ k :: post, Loc (insert v B) q := fun q hq =>
      loc_mono (Finset.subset_insert _ _) q (LocL_iff.1 hlks q hq)
    refine ⟨⟨hlS.trans (Finset.subset_insert _ _), hty, hyne, hyge, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
      Finset.Subset.refl _, Finset.subset_insert _ _⟩
    · rw [LocL_iff]
      intro q hq
      rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact hlks' q (by simp [hq])
      · exact lr
      · exact hlks' q (by simp [hq])
    · rw [ConnL_iff]
      intro q hq
      rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact ConnL_iff.1 hcS.1 q (by simp [hq])
      · exact cr
      · exact ConnL_iff.1 hcS.1 q (by simp [hq])
    · intro q hq u hu huq
      rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact hcS.2.1 q (by simp [hq]) u hu huq
      · rcases (vr u).1 huq with rfl | hh
        · exact absurd hu hvS
        · exact s1 (hcS.2.1 k (by simp) u hu hh)
      · exact hcS.2.1 q (by simp [hq]) u hu huq
    · have hp := hcS.2.2
      rw [List.pairwise_append] at hp ⊢
      obtain ⟨hp1, hp2, hp3⟩ := hp
      rw [List.pairwise_cons] at hp2 ⊢
      refine ⟨hp1, ⟨?_, hp2.2⟩, ?_⟩
      · intro b hb u hur hub
        rcases (vr u).1 hur with rfl | hh
        · exact absurd hub (hvks b (by simp [hb]))
        · exact hp2.1 b hb u hh hub
      · intro a ha b hb u hua hub
        rw [List.mem_cons] at hb
        rcases hb with rfl | hb
        · rcases (vr u).1 hub with rfl | hh
          · exact absurd hua (hvks a (by simp [ha]))
          · exact hp3 a ha k (by simp) u hua hh
        · exact hp3 a ha b (by simp [hb]) u hua hub
    · intro u
      rw [mem_verts, mem_verts]
      constructor
      · rintro (h | ⟨q, hq, huq⟩)
        · exact Or.inr (Or.inl h)
        · rw [List.mem_append, List.mem_cons] at hq
          rcases hq with hq | rfl | hq
          · exact Or.inr (Or.inr ⟨q, by simp [hq], huq⟩)
          · rcases (vr u).1 huq with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨k, by simp, h⟩)
          · exact Or.inr (Or.inr ⟨q, by simp [hq], huq⟩)
      · rintro (rfl | h | ⟨q, hq, huq⟩)
        · exact Or.inr ⟨r', by simp, (vr _).2 (Or.inl rfl)⟩
        · exact Or.inl h
        · rw [List.mem_append, List.mem_cons] at hq
          rcases hq with hq | rfl | hq
          · exact Or.inr ⟨q, by simp [hq], huq⟩
          · exact Or.inr ⟨r', by simp, (vr _).2 (Or.inr huq)⟩
          · exact Or.inr ⟨q, by simp [hq], huq⟩

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.Tables` -/

/-!
# `tables_wf` (work package C6a) and the unconditional table-size bounds

* `introC_wf` : introducing a new vertex `v ∉ B` keeps characteristics well-formed (`Wf B kmax → Wf (insert v B) kmax`),
  via the description `IR` of the results and `ir_aux` (`TablesIntroB`), then `good_norm`/`conn_norm`/`verts_norm`.
* `tables_wf`, `tablesWf : TablesWf` (the hypothesis of `CountTables`), and the unconditional
  `tables_length_le'`, `tables_length_le_of_width'`.
-/

/-! ### `Lax689794Proofs.Size.Tables` -/

/-!
# Size bounds (P1), part 4: table sizes, with the intermediate (pre-`dedup`) lists

`x := k + 2`.  For a good nice tree `nt` all of whose bags have at most `k + 2` vertices:

* `tables_length_le_pow`  : `|tables adj k nt| ≤ 2^(96 x^3)` (`tables` is duplicate-free, so this is the counting bound);
* `introC_length_le`     : `|introC (k+1) v N t| ≤ 2^(64 (b + k + 3)^3)` for `t ∈ tables adj k c`, `b = |c.bag|`;
* `forgetTable_pre_le`, `introTable_pre_le`, `joinTable_pre_le` : the lists *before* `dedup` are at most `2^(2000 x^3)`
  (the quadratic `dedup` then costs at most `2^(4000 x^3)` comparisons).
-/

end SourceModule63


theorem solution : type_of% @Lax689794Proofs.Chars.verified_ir_aux := @Lax689794Proofs.Chars.verified_ir_aux

/-
Source attribution
The treewidth algorithm and its correctness proof are from yuvalyitz/treewidth-lax, commit b6743cf02087f552d8f023581f4718e68c42e444. The word-RAM semantics are from lax-archive/lax-submissions, commit 9394e531cc51cb67a0214bca3f9264dfe97ba5c7, word-ram/. The local streaming header and uniform output bounds extend these sources. Project-local proof tactics have been expanded into ordinary Lean proof steps.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
