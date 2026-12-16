-- Prove2me | solution 1 for KarpovKarabekyan2026.two_ladder_criterion
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T08:28:20.652822+00:00
-- url     : https://prove2.me/submissions/8ff5ec96-186b-4cb9-acee-15dd00d7a6bf

import Theorems.hex_8a.hex_c6.Thm_KarpovKarabekyan2026_pile_lemma
import Theorems.hex_fa.hex_ef.Thm_KarpovKarabekyan2026_exchange_lemma
import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

set_option autoImplicit false

open Finset

namespace KKTwoLadderAux

open KarpovKarabekyan2026

/-- Total size of the `s`-levels strictly below `k`. -/
def Below {T : ℕ} (m : Fin T → ℕ) (s : Fin T → Bool) (k : Fin T) : ℕ :=
  ∑ i ∈ univ.filter (fun i => i < k ∧ s i = true), m i

/-- Total size of the `s`-levels strictly above `k`. -/
def Above {T : ℕ} (m : Fin T → ℕ) (s : Fin T → Bool) (k : Fin T) : ℕ :=
  ∑ i ∈ univ.filter (fun i => k < i ∧ s i = true), m i

/-- Total size of the `s`-levels. -/
def Tot {T : ℕ} (m : Fin T → ℕ) (s : Fin T → Bool) : ℕ :=
  ∑ i ∈ univ.filter (fun i => s i = true), m i

lemma Below_cs {T : ℕ} (m : Fin (T + 1) → ℕ) (s : Fin (T + 1) → Bool) (k : Fin T) :
    Below m s k.castSucc = Below (Fin.init m) (Fin.init s) k := by
  unfold Below
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  have : ¬ (Fin.last T < k.castSucc) := not_lt.mpr (Fin.castSucc_lt_last k).le
  simp [this, Fin.init]
  all_goals (apply Finset.sum_congr rfl; intro x _; congr)

lemma Below_last {T : ℕ} (m : Fin (T + 1) → ℕ) (s : Fin (T + 1) → Bool) :
    Below m s (Fin.last T) = Tot (Fin.init m) (Fin.init s) := by
  unfold Below Tot
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last, Fin.init]
  all_goals (apply Finset.sum_congr rfl; intro x _; congr)

lemma Tot_snoc {T : ℕ} (m : Fin (T + 1) → ℕ) (s : Fin (T + 1) → Bool) :
    Tot m s = Tot (Fin.init m) (Fin.init s) +
      (if s (Fin.last T) = true then m (Fin.last T) else 0) := by
  unfold Tot
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.init]
  all_goals (apply Finset.sum_congr rfl; intro x _; congr)

/-- The `s`-levels, placed consecutively from `x`, tile `[x, x + Tot)`. -/
lemma tiling (T : ℕ) : ∀ (m : Fin T → ℕ) (s : Fin T → Bool) (x v : ℤ),
    (univ.filter (fun k => s k = true ∧ x + (Below m s k : ℤ) ≤ v ∧
        v < x + (Below m s k : ℤ) + (m k : ℤ))).card =
      if x ≤ v ∧ v < x + (Tot m s : ℤ) then 1 else 0 := by
  induction T with
  | zero =>
    intro m s x v
    have : Tot m s = 0 := by simp [Tot]
    rw [this]; simp
  | succ T ih =>
    intro m s x v
    have h1 := ih (Fin.init m) (Fin.init s) x v
    rw [Finset.card_filter] at h1 ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Below_cs, Below_last, Tot_snoc]
    have h1' : (∑ k : Fin T, if s k.castSucc = true ∧ x + (Below (Fin.init m) (Fin.init s) k : ℤ)
        ≤ v ∧ v < x + (Below (Fin.init m) (Fin.init s) k : ℤ) + (m k.castSucc : ℤ)
        then 1 else 0) = if x ≤ v ∧ v < x + (Tot (Fin.init m) (Fin.init s) : ℤ) then 1 else 0 :=
      h1
    rw [h1']
    cases s (Fin.last T) <;> simp only [Bool.false_eq_true, false_and, if_false, if_true,
      true_and, add_zero] <;> split_ifs <;> push_cast at * <;> omega

lemma Below_succ {T : ℕ} (m : Fin T → ℕ) (s : Fin T → Bool) (a b : Fin T)
    (hab : b.val = a.val + 1) :
    Below m s b = Below m s a + (if s a = true then m a else 0) := by
  unfold Below
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ i : Fin T, (if i < b ∧ s i = true then m i else 0) =
      (if i < a ∧ s i = true then m i else 0) +
        (if a = i then (if s a = true then m a else 0) else 0) := by
    intro i
    by_cases hi : a = i
    · subst hi
      have h1 : a < b := by rw [Fin.lt_def]; omega
      simp [h1]
    · have h2 : (i < b) ↔ (i < a) := by
        rw [Fin.lt_def, Fin.lt_def]
        have : a.val ≠ i.val := fun h => hi (Fin.ext h)
        omega
      simp [h2, hi]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

lemma Above_succ {T : ℕ} (m : Fin T → ℕ) (s : Fin T → Bool) (a b : Fin T)
    (hab : b.val = a.val + 1) :
    Above m s a = Above m s b + (if s b = true then m b else 0) := by
  unfold Above
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ i : Fin T, (if a < i ∧ s i = true then m i else 0) =
      (if b < i ∧ s i = true then m i else 0) +
        (if b = i then (if s b = true then m b else 0) else 0) := by
    intro i
    by_cases hi : b = i
    · subst hi
      have h1 : a < b := by rw [Fin.lt_def]; omega
      simp [h1]
    · have h2 : (a < i) ↔ (b < i) := by
        rw [Fin.lt_def, Fin.lt_def]
        have : b.val ≠ i.val := fun h => hi (Fin.ext h)
        omega
      simp [h2, hi]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

lemma decomp {T : ℕ} (m : Fin T → ℕ) (s : Fin T → Bool) (k : Fin T) :
    Below m s k + (if s k = true then m k else 0) + Above m s k = Tot m s := by
  unfold Below Above Tot
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  have : (if s k = true then m k else 0) = ∑ i, (if k = i then (if s i = true then m i else 0)
      else 0) := by rw [Finset.sum_ite_eq]; simp
  rw [this, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i k with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]; exact fun e => absurd e (ne_of_gt h)
  · subst h; simp
  · simp [h, h.ne', not_lt.mpr h.le]; exact fun e => absurd e (ne_of_lt h)

end KKTwoLadderAux

open KarpovKarabekyan2026 KKTwoLadderAux in
theorem solution (T u : ℕ) (m : Fin T → ℕ) (hpos : ∀ k, 0 < m k)
    (heven : ∀ k, Even (m k)) (hsum : ∑ k, m k = 4 * u) (c : Fin T → Bool)
    (hc : IsValidColouring m u c) (hα : sumA m c % 4 = 2) (hβ : sumB m c % 4 = 2) :
    IsCHPattern (List.ofFn m) := by
  let nc : Fin T → Bool := fun i => !c i
  have totA : Tot m c = sumA m c := rfl
  have totB : Tot m nc = sumB m c := by
    unfold Tot sumB; congr 1; ext i; simp [nc]
  have belowA : ∀ k, Below m c k = sumABelow m c k := fun _ => rfl
  have aboveB : ∀ k, Above m nc k = sumBAbove m c k := by
    intro k; unfold Above sumBAbove; congr 1; ext i; simp [nc]
  have hAB : sumA m c + sumB m c = 4 * u := by
    unfold sumA sumB
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not univ (fun k : Fin T => c k = true)]
    congr 2
    ext k; simp
  obtain ⟨κ, hodd, hcount⟩ := exchange_lemma (sumA m c) (sumB m c) (2 * u) hα hβ (by omega)
  set α := sumA m c with hαdef
  set β := sumB m c with hβdef
  set x : ℕ := (β + 6) / 4 with hx
  have hxα : u ≤ x + α := by omega
  have hy : (β + 6) / 4 + α - 2 * u / 2 = x + α - u := by omega
  let y : ℤ := (x : ℤ) + α - u
  let g : Fin T → ℤ := fun k =>
    if c k = true then (x : ℤ) + (Below m c k : ℤ) else y + (Below m nc k : ℤ)
  -- condition (i): the multiset of weights is the union of the two ladders
  have hi : ∀ v : ℤ,
      (univ.filter (fun t : Fin (2 * (2 * u)) =>
          (((((t : ℕ) + 1) + ((κ t : ℕ) + 1) + 1) / 2 : ℕ) : ℤ) = v)).card =
        (univ.filter (fun k : Fin T => g k ≤ v ∧ v < g k + m k)).card := by
    intro v
    have rhs : (univ.filter (fun k : Fin T => g k ≤ v ∧ v < g k + m k)).card =
        (if (x : ℤ) ≤ v ∧ v < x + (α : ℤ) then 1 else 0) +
          (if y ≤ v ∧ v < y + (β : ℤ) then 1 else 0) := by
      have tA := tiling T m c x v
      have tB := tiling T m nc y v
      rw [totA] at tA; rw [totB] at tB
      rw [← tA, ← tB, Finset.card_filter, Finset.card_filter, Finset.card_filter,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      cases hck : c k <;> simp [g, hck, nc]
    rw [rhs]
    rcases lt_or_ge v 0 with hv | hv
    · have : univ.filter (fun t : Fin (2 * (2 * u)) =>
          (((((t : ℕ) + 1) + ((κ t : ℕ) + 1) + 1) / 2 : ℕ) : ℤ) = v) = ∅ := by
        ext t; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; omega
      rw [this, Finset.card_empty]
      have hy0 : (0 : ℤ) ≤ y := by simp only [y]; omega
      rw [if_neg (fun h => by omega), if_neg (fun h => by omega)]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, v = (n : ℤ) := ⟨v.toNat, by omega⟩
      have hc' := hcount n
      have e : univ.filter (fun t : Fin (2 * (2 * u)) =>
          (((((t : ℕ) + 1) + ((κ t : ℕ) + 1) + 1) / 2 : ℕ) : ℤ) = (n : ℤ)) =
          univ.filter (fun t : Fin (2 * (2 * u)) =>
            (((t : ℕ) + 1) + ((κ t : ℕ) + 1) + 1) / 2 = n) := by
        ext t; simp only [mem_filter, mem_univ, true_and, Nat.cast_inj]
      rw [e, hc', hy]
      simp only [y]
      split_ifs <;> push_cast at * <;> omega
  -- condition (ii): consecutive levels
  have hii : ∀ (k : ℕ) (hk : k + 1 < T),
      g ⟨k, by omega⟩ + ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k), (m i : ℤ) <
        g ⟨k + 1, hk⟩ + ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k + 1), (m i : ℤ) := by
    intro k hk
    set a : Fin T := ⟨k, by omega⟩ with ha
    set b : Fin T := ⟨k + 1, hk⟩ with hb
    have hMb : ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k + 1), (m i : ℤ) =
        ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k), (m i : ℤ) + m b := by
      rw [Finset.sum_filter, Finset.sum_filter]
      have : (m b : ℤ) = ∑ i, (if b = i then (m i : ℤ) else 0) := by
        rw [Finset.sum_ite_eq]; simp
      rw [this, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : b = i
      · subst hi; simp [b]
      · have : i.val ≠ k + 1 := fun h => hi (Fin.ext (by simp [b, h]))
        by_cases hik : i.val ≤ k
        · simp [hik, hi, show i.val ≤ k + 1 by omega]
        · simp [hik, hi, show ¬ i.val ≤ k + 1 by omega]
    rw [hMb]
    have hV : (c a = true → c b = false → sumABelow m c a + sumBAbove m c b < 3 * u) ∧
        (c a = false → c b = true →
          3 * u < sumABelow m c a + sumBAbove m c b + m a + m b) := hc k hk
    rw [← belowA, ← aboveB] at hV
    have bA := Below_succ m c a b rfl
    have bB := Below_succ m nc a b rfl
    have aB := Above_succ m nc a b rfl
    have dB := decomp m nc a
    rw [totB] at dB
    have na : nc a = !c a := rfl
    have nb : nc b = !c b := rfl
    simp only [na, nb] at bB aB dB
    have pa := hpos a
    have pb := hpos b
    have gA : ∀ k', c k' = true → g k' = (x : ℤ) + (Below m c k' : ℤ) := by
      intro k' h; simp only [g, h, if_true]
    have gB : ∀ k', c k' = false → g k' = (x : ℤ) + α - u + (Below m nc k' : ℤ) := by
      intro k' h; simp only [g, h, y]; simp
    cases hca : c a <;> cases hcb : c b <;>
      simp only [hca, hcb, Bool.not_false, Bool.not_true, if_true, if_false,
        Bool.false_eq_true] at bA bB aB dB hV
    · rw [gB a hca, gB b hcb]; push_cast; omega
    · have := hV.2 trivial trivial
      rw [gB a hca, gA b hcb]; push_cast; omega
    · have := hV.1 trivial trivial
      have dB' := decomp m nc b
      rw [totB] at dB'
      simp only [nb, hcb, Bool.not_false, if_true] at dB'
      rw [gA a hca, gB b hcb]; push_cast; omega
    · rw [gA a hca, gA b hcb]; push_cast; omega
  have hsum2 : ∑ k, m k = 2 * (2 * u) := by omega
  obtain ⟨P, hCH, hpat, -⟩ := pile_lemma (2 * u) T κ hodd m hpos hsum2 g hi hii
  refine ⟨2 * u, by rw [List.sum_ofFn]; omega, ?_⟩
  have hS : (List.ofFn m).sum = 2 * (2 * u) := by rw [List.sum_ofFn]; omega
  rw [hS]
  exact ⟨P, hCH, hpat⟩
