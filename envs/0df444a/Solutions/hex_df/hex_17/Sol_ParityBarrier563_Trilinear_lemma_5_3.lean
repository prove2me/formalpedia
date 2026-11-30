-- Prove2me | solution 1 for ParityBarrier563.Trilinear.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:55:01.441203+00:00
-- url     : https://prove2.me/submissions/78069e4c-d858-4eb0-bfae-b3ad0bf20175

import Mathlib
set_option autoImplicit false
open scoped Pointwise
open Finset

namespace ParityBarrier563.Trilinear.L53Aux

def E (A : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter
    (fun e => e.1 < e.2 ∧ ∃ a ∈ A, ∃ a' ∈ A, a + e.2 = a' + e.1)

def U (F : Finset (ℕ × ℕ)) : Finset ℕ := F.biUnion (fun e => {e.1, e.2})

lemma card_add_of_noPair (A T : Finset ℕ) (n : ℕ) (hT : T ⊆ range n)
    (hp : ¬ ∃ e ∈ E A n, e.1 ∈ T ∧ e.2 ∈ T) : (A + T).card = A.card * T.card := by
  rw [add_def, card_image_of_injOn, card_product]
  rintro ⟨a, j⟩ ha ⟨a', j'⟩ ha' heq
  simp only [coe_product, Set.mem_prod, mem_coe] at ha ha'
  simp only at heq
  rcases lt_trichotomy j j' with h | h | h
  · exfalso; apply hp
    refine ⟨(j, j'), ?_, ha.2, ha'.2⟩
    simp only [E, mem_filter, mem_product]
    exact ⟨⟨mem_range.mp (hT ha.2) |> mem_range.mpr, hT ha'.2⟩, h, a', ha'.1, a, ha.1, by omega⟩
  · subst h; simp only [Prod.mk.injEq, and_true]; omega
  · exfalso; apply hp
    refine ⟨(j', j), ?_, ha'.2, ha.2⟩
    simp only [E, mem_filter, mem_product]
    exact ⟨⟨hT ha'.2, hT ha.2⟩, h, a, ha.1, a', ha'.1, by omega⟩

lemma U_insert (e : ℕ × ℕ) (F : Finset (ℕ × ℕ)) : U (insert e F) = {e.1, e.2} ∪ U F := by
  simp [U, biUnion_insert]

lemma det (A : Finset ℕ) (n : ℕ) (h : ℕ) : ∀ T : Finset ℕ, T ⊆ range n →
    (¬ ∃ F : Finset (ℕ × ℕ), F ⊆ E A n ∧ F.card = h ∧ (U F).card = 2 * h ∧ U F ⊆ T) →
    A.card * T.card ≤ (A + T).card + 2 * h * A.card := by
  induction h with
  | zero =>
    intro T _ hno
    exact absurd ⟨∅, empty_subset _, rfl, by simp [U], by simp [U]⟩ hno
  | succ h ih =>
    intro T hT hno
    by_cases hp : ∃ e ∈ E A n, e.1 ∈ T ∧ e.2 ∈ T
    · obtain ⟨e, he, h1, h2⟩ := hp
      have hlt : e.1 < e.2 := (mem_filter.mp he).2.1
      set T' := (T.erase e.1).erase e.2 with hT'
      have hcard : T'.card + 2 = T.card := by
        rw [hT', card_erase_of_mem (mem_erase.mpr ⟨by omega, h2⟩), card_erase_of_mem h1]
        have : 2 ≤ T.card := by
          have : ({e.1, e.2} : Finset ℕ) ⊆ T := by
            intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          have := card_le_card this
          rw [card_pair (by omega)] at this; exact this
        omega
      have hT's : T' ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
      have ih' := ih T' (hT's.trans hT) (by
        rintro ⟨F, hFE, hFc, hUc, hUT⟩
        apply hno
        have he1 : e.1 ∉ U F := fun hm => by
          have := hUT hm; simp [hT'] at this
        have he2 : e.2 ∉ U F := fun hm => by
          have := hUT hm; simp [hT'] at this
        have heF : e ∉ F := fun hm => he1 (by simp only [U, mem_biUnion]; exact ⟨e, hm, by simp⟩)
        refine ⟨insert e F, insert_subset he hFE, by rw [card_insert_of_notMem heF, hFc], ?_, ?_⟩
        · rw [U_insert, card_union_of_disjoint, card_pair (by omega), hUc]
          · ring
          · rw [disjoint_left]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [U_insert]; apply union_subset
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · exact hUT.trans hT's)
      have hmono : (A + T').card ≤ (A + T).card := card_le_card (add_subset_add_left hT's)
      rw [← hcard]; nlinarith
    · rw [card_add_of_noPair A T n hT hp]; omega

lemma card_E_le (A : Finset ℕ) (n : ℕ) : (E A n).card ≤ n * A.card ^ 2 := by
  have hsub : E A n ⊆ ((range n) ×ˢ (A ×ˢ A)).image (fun x => (x.1, x.1 + x.2.2 - x.2.1)) := by
    intro e he
    simp only [E, mem_filter, mem_product, mem_range] at he
    obtain ⟨⟨h1, _⟩, hlt, a, ha, a', ha', heq⟩ := he
    simp only [mem_image, mem_product, mem_range, Prod.exists]
    refine ⟨e.1, a, a', ⟨h1, ha, ha'⟩, ?_⟩
    ext <;> simp <;> omega
  calc (E A n).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = n * A.card ^ 2 := by rw [card_product, card_product, card_range]; ring


lemma prob_superset (n : ℕ) (p : ℝ) (S : Finset ℕ) (hS : S ⊆ range n) :
    ∑ T ∈ (range n).powerset, p ^ T.card * (1 - p) ^ (n - T.card) * (if S ⊆ T then (1:ℝ) else 0)
      = p ^ S.card := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have key : ∑ T ∈ ((range n).powerset).filter (fun T => S ⊆ T), p ^ T.card * (1 - p) ^ (n - T.card)
      = ∑ T' ∈ (range n \ S).powerset, p ^ S.card * (p ^ T'.card * (1 - p) ^ ((range n \ S).card - T'.card)) := by
    symm
    apply sum_bij' (fun T' _ => S ∪ T') (fun T _ => T \ S)
    · intro T' hT'; simp only [mem_filter, mem_powerset] at hT' ⊢
      exact ⟨union_subset hS (hT'.trans sdiff_subset), subset_union_left⟩
    · intro T hT; simp only [mem_filter, mem_powerset] at hT ⊢
      exact sdiff_subset_sdiff hT.1 (subset_refl _)
    · intro T' hT'; simp only [mem_powerset] at hT'
      rw [union_sdiff_left]; exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hT' sdiff_disjoint)
    · intro T hT; simp only [mem_filter] at hT; exact union_sdiff_of_subset hT.2
    · intro T' hT'; simp only [mem_powerset] at hT'
      have hd : Disjoint S T' := disjoint_of_subset_right hT' disjoint_sdiff
      rw [card_union_of_disjoint hd, card_sdiff_of_subset hS, card_range, pow_add]
      have : n - (S.card + T'.card) = n - S.card - T'.card := by omega
      rw [this]; ring
  rw [key, ← mul_sum, sum_pow_mul_eq_add_pow]; simp


def G (A : Finset ℕ) (n h : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (powersetCard h (E A n)).filter (fun F => (U F).card = 2 * h)

lemma U_sub (A : Finset ℕ) (n : ℕ) (F : Finset (ℕ × ℕ)) (hF : F ⊆ E A n) : U F ⊆ range n := by
  intro x hx
  simp only [U, mem_biUnion] at hx
  obtain ⟨e, he, hx⟩ := hx
  have := hF he
  simp only [E, mem_filter, mem_product] at this
  simp at hx; rcases hx with rfl | rfl
  · exact this.1.1
  · exact this.1.2

lemma sum_bound (n u h : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 2 * (h:ℝ) ≤ p * n / 4) :
    (∑ T ∈ (range n).powerset,
        p ^ T.card * (1 - p) ^ (n - T.card) *
          (if ∃ A ∈ (range n).powerset, A.card ≤ u ∧
              ((A + T).card : ℝ) < (A.card : ℝ) * ((T.card : ℝ) - p * n / 4)
            then (1 : ℝ) else 0)) ≤
      ∑ A ∈ ((range n).powerset.filter (fun A => A.card ≤ u)), ((G A n h).card : ℝ) * p ^ (2 * h) := by
  have hind : ∀ T ∈ (range n).powerset,
      (if ∃ A ∈ (range n).powerset, A.card ≤ u ∧
              ((A + T).card : ℝ) < (A.card : ℝ) * ((T.card : ℝ) - p * n / 4)
            then (1 : ℝ) else 0) ≤
      ∑ A ∈ ((range n).powerset.filter (fun A => A.card ≤ u)),
        ∑ F ∈ G A n h, (if U F ⊆ T then (1:ℝ) else 0) := by
    intro T hT
    have hnn : ∀ A ∈ ((range n).powerset.filter (fun A => A.card ≤ u)),
        0 ≤ ∑ F ∈ G A n h, (if U F ⊆ T then (1:ℝ) else 0) :=
      fun A _ => sum_nonneg (fun F _ => by split_ifs <;> norm_num)
    split_ifs with hb
    · obtain ⟨A, hA, hAu, hlt⟩ := hb
      have hex : ∃ F : Finset (ℕ × ℕ), F ⊆ E A n ∧ F.card = h ∧ (U F).card = 2 * h ∧ U F ⊆ T := by
        by_contra hno
        have hd := det A n h T (mem_powerset.mp hT) hno
        have hd' : (A.card : ℝ) * T.card ≤ (A + T).card + 2 * h * A.card := by exact_mod_cast hd
        have hA0 : (0:ℝ) ≤ A.card := by positivity
        nlinarith
      obtain ⟨F, hFE, hFc, hUc, hUT⟩ := hex
      have hFG : F ∈ G A n h := by
        simp only [G, mem_filter, mem_powersetCard]; exact ⟨⟨hFE, hFc⟩, hUc⟩
      have hAm : A ∈ ((range n).powerset.filter (fun A => A.card ≤ u)) := mem_filter.mpr ⟨hA, hAu⟩
      calc (1:ℝ) = (if U F ⊆ T then (1:ℝ) else 0) := by rw [if_pos hUT]
        _ ≤ ∑ F ∈ G A n h, (if U F ⊆ T then (1:ℝ) else 0) :=
            single_le_sum (f := fun F => (if U F ⊆ T then (1:ℝ) else 0))
              (fun F _ => by split_ifs <;> norm_num) hFG
        _ ≤ _ := single_le_sum hnn hAm
    · exact sum_nonneg hnn
  calc _ ≤ ∑ T ∈ (range n).powerset, p ^ T.card * (1 - p) ^ (n - T.card) *
        ∑ A ∈ ((range n).powerset.filter (fun A => A.card ≤ u)),
          ∑ F ∈ G A n h, (if U F ⊆ T then (1:ℝ) else 0) := by
        apply sum_le_sum; intro T hT
        apply mul_le_mul_of_nonneg_left (hind T hT)
        have : 0 ≤ 1 - p := by linarith
        positivity
    _ = ∑ A ∈ ((range n).powerset.filter (fun A => A.card ≤ u)), ∑ F ∈ G A n h,
          ∑ T ∈ (range n).powerset, p ^ T.card * (1 - p) ^ (n - T.card) *
            (if U F ⊆ T then (1:ℝ) else 0) := by
        simp_rw [mul_sum]
        rw [sum_comm]; apply sum_congr rfl; intro A _; rw [sum_comm]
    _ = _ := by
        apply sum_congr rfl; intro A _
        rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
        apply sum_congr rfl; intro F hF
        simp only [G, mem_filter, mem_powersetCard] at hF
        rw [prob_superset n p (U F) (U_sub A n F hF.1.1), hF.2]; simp

lemma card_G_le (A : Finset ℕ) (n h u : ℕ) (hA : A.card ≤ u) :
    (G A n h).card ≤ (n * u ^ 2).choose h := by
  calc (G A n h).card ≤ (powersetCard h (E A n)).card := card_filter_le _ _
    _ = (E A n).card.choose h := card_powersetCard _ _
    _ ≤ (n * u ^ 2).choose h := Nat.choose_le_choose _
        ((card_E_le A n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 2)))

lemma card_family_le (n u : ℕ) (hn1 : 1 ≤ n) :
    ((range n).powerset.filter (fun A => A.card ≤ u)).card ≤ (u + 1) * n ^ u := by
  have hsub : (range n).powerset.filter (fun A => A.card ≤ u) ⊆
      (range (u + 1)).biUnion (fun j => powersetCard j (range n)) := by
    intro A hA
    simp only [mem_filter, mem_powerset] at hA
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨A.card, by omega, hA.1, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ j ∈ range (u + 1), (powersetCard j (range n)).card := card_biUnion_le
    _ ≤ ∑ j ∈ range (u + 1), n ^ u := by
        apply sum_le_sum; intro j hj
        rw [card_powersetCard, card_range]
        have hn : 0 < n := hn1
        exact (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right hn (by simp at hj; omega))
    _ = (u + 1) * n ^ u := by simp


lemma term_le (n u h : ℕ) (p s r : ℝ) (hp : 0 ≤ p) (hs : 44 ≤ s) (hr0 : 0 ≤ r)
    (hur : (u:ℝ) ≤ r) (hps : p * s ^ 20 = r ^ 4) (hrs : r ≤ s ^ 3)
    (hh0 : 0 < h) (hh : p * n ≤ 16 * h) :
    ((n * u ^ 2 : ℕ) : ℝ) ^ h / (h.factorial : ℝ) * p ^ (2 * h) ≤ (1 / s) ^ h := by
  have hs0 : 0 < s := by linarith
  have hhR : (0:ℝ) < h := by exact_mod_cast hh0
  set X : ℝ := (n : ℝ) * u ^ 2 * p ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : ((n * u ^ 2 : ℕ) : ℝ) ^ h / (h.factorial : ℝ) * p ^ (2 * h)
      = (X / h) ^ h * ((h:ℝ) ^ h / h.factorial) := by
    rw [hX, div_pow, pow_mul]; push_cast
    field_simp
    ring
  have hfac : (h:ℝ) ^ h / h.factorial ≤ Real.exp 1 ^ h := by
    rw [Real.exp_one_pow]; exact Real.pow_div_factorial_le_exp _ (by positivity) _
  have hXh : X / h ≤ 16 * u ^ 2 * p := by
    rw [div_le_iff₀ hhR, hX]
    have hu0 : (0:ℝ) ≤ u ^ 2 * p := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hh hu0]
  have hup : (u:ℝ) ^ 2 * p ≤ 1 / s ^ 2 := by
    have h1 : (u:ℝ) ^ 2 * p * s ^ 20 ≤ s ^ 18 := by
      have hu2 : (u:ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hur 2
      have hr6 : r ^ 6 ≤ s ^ 18 := by
        have := pow_le_pow_left₀ hr0 hrs 6
        calc r ^ 6 ≤ (s ^ 3) ^ 6 := this
          _ = s ^ 18 := by ring
      calc (u:ℝ) ^ 2 * p * s ^ 20 = u ^ 2 * (p * s ^ 20) := by ring
        _ ≤ r ^ 2 * r ^ 4 := by rw [hps]; exact mul_le_mul_of_nonneg_right hu2 (by positivity)
        _ = r ^ 6 := by ring
        _ ≤ s ^ 18 := hr6
    rw [le_div_iff₀ (by positivity)]
    have : (u:ℝ) ^ 2 * p * s ^ 2 * s ^ 18 ≤ 1 * s ^ 18 := by
      calc (u:ℝ) ^ 2 * p * s ^ 2 * s ^ 18 = u ^ 2 * p * s ^ 20 := by ring
        _ ≤ s ^ 18 := h1
        _ = 1 * s ^ 18 := by ring
    exact le_of_mul_le_mul_right this (by positivity)
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hy : X / h * Real.exp 1 ≤ 1 / s := by
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    calc X / h * Real.exp 1 ≤ 16 * u ^ 2 * p * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hXh he0.le
      _ = 16 * Real.exp 1 * (u ^ 2 * p) := by ring
      _ ≤ 16 * Real.exp 1 * (1 / s ^ 2) := mul_le_mul_of_nonneg_left hup (by positivity)
      _ ≤ 1 / s := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hs0]
          nlinarith
  rw [e1]
  calc (X / h) ^ h * ((h:ℝ) ^ h / h.factorial) ≤ (X / h) ^ h * Real.exp 1 ^ h :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (X / h * Real.exp 1) ^ h := by rw [mul_pow]
    _ ≤ (1 / s) ^ h := pow_le_pow_left₀ (by positivity) hy h

end ParityBarrier563.Trilinear.L53Aux

open ParityBarrier563.Trilinear.L53Aux in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ, 2 ≤ M ∧ ∀ (n : ℕ) (p : ℝ) (u : ℕ),
      0 ≤ p → p ≤ 1 → M ≤ p * n → p * n ≤ (n : ℝ) ^ ((3 : ℝ) / 5) →
      1 ≤ u → (u : ℝ) ≤ (p * n) ^ ((1 : ℝ) / 4) →
      (∑ T ∈ (Finset.range n).powerset,
        p ^ T.card * (1 - p) ^ (n - T.card) *
          (if ∃ A ∈ (Finset.range n).powerset, A.card ≤ u ∧
              ((A + T).card : ℝ) < (A.card : ℝ) * ((T.card : ℝ) - p * n / 4)
            then (1 : ℝ) else 0)) ≤
        (n : ℝ) ^ (-(c * (p * n))) := by
  refine ⟨1 / 320, by norm_num, (44:ℝ) ^ 12, by norm_num, ?_⟩
  intro n p u hp0 hp1 hM hPn hu1 hur
  set P : ℝ := p * n with hP
  have hPpos : 0 < P := lt_of_lt_of_le (by norm_num) hM
  have hn0 : (n:ℝ) ≠ 0 := by intro h0; rw [hP, h0, mul_zero] at hPpos; linarith
  have hnpos : (0:ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn0)
  set s : ℝ := (n:ℝ) ^ ((1:ℝ) / 20) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hnpos _
  have hsn : s ^ 20 = (n:ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
  have hs12 : (n : ℝ) ^ ((3 : ℝ) / 5) = s ^ 12 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
  set r : ℝ := P ^ ((1:ℝ) / 4) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hPpos.le _
  have hrP : r ^ 4 = P := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]; norm_num
  have hP12 : P ≤ s ^ 12 := hs12 ▸ hPn
  have hs44 : 44 ≤ s := by
    have : (44:ℝ) ^ 12 ≤ s ^ 12 := hM.trans hP12
    exact (pow_le_pow_iff_left₀ (by norm_num) hs0.le (by norm_num)).mp this
  have hr44 : (44:ℝ) ^ 3 ≤ r := by
    have : ((44:ℝ) ^ 3) ^ 4 ≤ r ^ 4 := by rw [hrP]; refine le_trans (le_of_eq (by ring)) hM
    exact (pow_le_pow_iff_left₀ (by norm_num) hr0 (by norm_num)).mp this
  have hrs : r ≤ s ^ 3 := by
    have : r ^ 4 ≤ (s ^ 3) ^ 4 := by rw [hrP]; refine hP12.trans (le_of_eq (by ring))
    exact (pow_le_pow_iff_left₀ hr0 (by positivity) (by norm_num)).mp this
  set h : ℕ := ⌊P / 8⌋₊ with hhdef
  have hh_le : (h:ℝ) ≤ P / 8 := Nat.floor_le (by positivity)
  have hh_ge : P / 8 < h + 1 := Nat.lt_floor_add_one _
  have hP16 : 16 ≤ P := by
    have : (16:ℝ) ≤ 44 ^ 12 := by norm_num
    linarith
  have hh0 : 0 < h := by
    have : (0:ℝ) < h := by linarith
    exact_mod_cast this
  have hn2R : (2:ℝ) ≤ n := by
    rw [← hsn]; nlinarith [pow_le_pow_left₀ (by norm_num) hs44 20]
  have hn2 : 2 ≤ n := by exact_mod_cast hn2R
  have hu_r : (u:ℝ) ≤ r := hur
  have hps : p * s ^ 20 = r ^ 4 := by rw [hsn, hrP]
  have step1 := sum_bound n u h p hp0 hp1 (by linarith)
  have hcount : ((((range n).powerset.filter (fun A => A.card ≤ u)).card : ℕ) : ℝ) ≤ (n:ℝ) ^ (2 * u) := by
    have h1 := card_family_le n u (by omega)
    have h2 : u + 1 ≤ n ^ u := by
      have := Nat.lt_two_pow_self (n := u)
      have : 2 ^ u ≤ n ^ u := Nat.pow_le_pow_left hn2 u
      omega
    have h3 : (u + 1) * n ^ u ≤ n ^ (2 * u) := by
      calc (u + 1) * n ^ u ≤ n ^ u * n ^ u := Nat.mul_le_mul_right _ h2
        _ = n ^ (2 * u) := by ring
    exact_mod_cast h1.trans h3
  have hterm := term_le n u h p s r hp0 hs44 hr0 hu_r hps hrs hh0 (by linarith)
  have step2 : ∑ A ∈ ((range n).powerset.filter (fun A => A.card ≤ u)), ((G A n h).card : ℝ) * p ^ (2 * h)
      ≤ (n:ℝ) ^ (2 * u) * (1 / s) ^ h := by
    calc _ ≤ ∑ A ∈ ((range n).powerset.filter (fun A => A.card ≤ u)),
            (((n * u ^ 2 : ℕ) : ℝ) ^ h / (h.factorial : ℝ) * p ^ (2 * h)) := by
          apply sum_le_sum; intro A hA
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := card_G_le A n h u (mem_filter.mp hA).2
          calc ((G A n h).card : ℝ) ≤ (((n * u ^ 2).choose h : ℕ) : ℝ) := by exact_mod_cast this
            _ ≤ _ := Nat.choose_le_pow_div h (n * u ^ 2)
      _ = (((range n).powerset.filter (fun A => A.card ≤ u)).card : ℝ) *
            (((n * u ^ 2 : ℕ) : ℝ) ^ h / (h.factorial : ℝ) * p ^ (2 * h)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (n:ℝ) ^ (2 * u) * (1 / s) ^ h :=
          mul_le_mul hcount hterm (by positivity) (by positivity)
  have step3 : (n:ℝ) ^ (2 * u) * (1 / s) ^ h ≤ (n : ℝ) ^ (-((1 / 320 : ℝ) * P)) := by
    have hL : (n:ℝ) ^ (2 * u) * (1 / s) ^ h = s ^ (((40 * u : ℕ) : ℝ) - h) := by
      rw [Real.rpow_sub hs0, Real.rpow_natCast, Real.rpow_natCast, one_div, inv_pow,
        div_eq_mul_inv, ← hsn, ← pow_mul]; ring_nf
    have hR : (n : ℝ) ^ (-((1 / 320 : ℝ) * P)) = s ^ (20 * (-((1 / 320 : ℝ) * P))) := by
      rw [Real.rpow_mul hs0.le, ← hsn]; norm_cast
    rw [hL, hR]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    push_cast
    have hr3 : (656:ℝ) ≤ r ^ 3 := by
      have : (44:ℝ) ^ 3 ≤ r := hr44
      nlinarith [pow_le_pow_left₀ (by norm_num) this 3]
    have : 16 * (40 * r + 1) ≤ r ^ 4 := by nlinarith
    nlinarith
  exact (step1.trans step2).trans step3
