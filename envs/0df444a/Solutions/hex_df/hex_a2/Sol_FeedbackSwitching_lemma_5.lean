-- Prove2me | solution 1 for FeedbackSwitching.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T23:12:26.758155+00:00
-- url     : https://prove2.me/submissions/546a8131-1ccc-443a-92a4-9d8b12ab8aa9

import Mathlib
import Definitions.hex_78.hex_8b.Def_FeedbackSwitching_tScore

open Matrix FeedbackSwitching

open scoped Classical

lemma fs5_pointwise {K : ℕ} (A : Fin K → Fin K → Prop) (hAloop : ∀ i, ¬ A i i)
    (P : Matrix (Fin K) (Fin K) ℝ) (hPd : ∀ s, P s s ≠ 0) (ℓ : Fin K → ℝ) (i j : Fin K) :
    P i j * tScore A P ℓ i j =
      P i j * (if A i j then ℓ i - ℓ j else 0) -
        (if j = i then ∑ k, P i k * (if A i k then ℓ i - ℓ k else 0) else 0) := by
  unfold tScore
  by_cases hji : j = i
  · subst hji
    have hs : ∑ k ∈ Finset.univ.erase j, P j k * (if A j k then ℓ j - ℓ k else 0) =
        ∑ k, P j k * (if A j k then ℓ j - ℓ k else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp [hAloop j]
    simp only [if_true, hAloop j, if_false, hs]
    field_simp [hPd j]
    ring
  · simp [hji]

theorem solution {K : ℕ} (A : Fin K → Fin K → Prop) (hA : IsTournament A)
    (P : Matrix (Fin K) (Fin K) ℝ) (p : Fin K → ℝ) (hp : IsPosProbVec p)
    (hP : IsTransitionMatrix P) (hrev : IsReversible P p) (hhold : ∀ s, 1 / 2 ≤ P s s) :
    IsScoreRule A P p (fun _ ℓ s j => tScore A P ℓ s j) := by
  have hAloop : ∀ i, ¬ A i i := hA.1
  have hAtour : ∀ i j, i ≠ j → (A i j ↔ ¬ A j i) := hA.2
  have hPd : ∀ s, P s s ≠ 0 := fun s => by linarith [hhold s]
  set c : (Fin K → ℝ) → Fin K → Fin K → ℝ := fun ℓ i j => if A i j then ℓ i - ℓ j else 0
    with hc
  have hpt : ∀ ℓ i j, P i j * tScore A P ℓ i j =
      P i j * c ℓ i j - (if j = i then ∑ k, P i k * c ℓ i k else 0) :=
    fun ℓ i j => fs5_pointwise A hAloop P hPd ℓ i j
  intro t ℓ hℓ
  beta_reduce
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (i)
    intro s ℓ' _ hsame
    have h : ∀ i, A s i → ℓ s - ℓ i = ℓ' s - ℓ' i := fun i hi =>
      hsame s i (Or.inl rfl) (Or.inr hi)
    funext j
    unfold tScore
    split_ifs with h1 h2
    · congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h3
      · rw [h i h3]
      · rfl
    · exact h j h2
    · rfl
  · -- (ii)
    intro s
    simp only [hpt]
    rw [Finset.sum_sub_distrib]
    simp
  · -- (iii) off-diagonal
    intro s j hjs
    simp only [tScore, hjs, if_false]
    split_ifs
    · have := hℓ s; have := hℓ j
      rw [abs_le]; constructor <;> linarith
    · simp
  · -- (iii) diagonal
    intro s
    have hPs1 : P s s ≤ 1 := by
      have := hP.2 s
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at this
      have : 0 ≤ ∑ k ∈ Finset.univ.erase s, P s k :=
        Finset.sum_nonneg fun k _ => hP.1 s k
      linarith
    have hPpos : 0 < P s s := by linarith [hhold s]
    have hd : P s s * tScore A P ℓ s s = - ∑ k, P s k * c ℓ s k := by
      rw [hpt]; simp [hc, hAloop s]
    have hbound : |∑ k, P s k * c ℓ s k| ≤ 1 - P s s := by
      calc |∑ k, P s k * c ℓ s k| ≤ ∑ k, |P s k * c ℓ s k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, P s k * (if k = s then 0 else 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hP.1 s k)]
          refine mul_le_mul_of_nonneg_left ?_ (hP.1 s k)
          by_cases hks : k = s
          · subst hks; simp [hc, hAloop k]
          · simp only [hks, if_false, hc]
            split_ifs
            · have := hℓ s; have := hℓ k
              rw [abs_le]; constructor <;> linarith
            · simp
        _ = 1 - P s s := by
          simp only [mul_ite, mul_zero, mul_one]
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_ne',
            Finset.sum_erase_eq_sub (Finset.mem_univ s), hP.2 s]
    have heq : tScore A P ℓ s s = -(∑ k, P s k * c ℓ s k) / P s s := by
      field_simp; linarith [hd]
    rw [heq, abs_div, abs_neg, abs_of_pos hPpos, div_le_iff₀ hPpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hPs1) (by linarith [hhold s] : (0 : ℝ) ≤ 2 * P s s - 1)]
  · -- (iv)
    intro g
    set w : Fin K → Fin K → ℝ := fun i j => p i * P i j with hw
    have hwsymm : ∀ i j, w i j = w j i := fun i j => hrev i j
    set f : Fin K → Fin K → ℝ := fun i j => w i j * (ℓ i - ℓ j) * (g i - g j) with hf
    have hfsymm : ∀ i j, f i j = f j i := fun i j => by simp only [hf, hwsymm i j]; ring
    have hL : ∑ i, ∑ j, p i * P i j * tScore A P ℓ i j * g j =
        -∑ i, ∑ j, (if A i j then f i j else 0) := by
      have : ∀ i j, p i * P i j * tScore A P ℓ i j * g j =
          p i * (P i j * c ℓ i j) * g j -
            p i * (if j = i then ∑ k, P i k * c ℓ i k else 0) * g j := by
        intro i j; rw [mul_assoc (p i), hpt]; ring
      simp only [this, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hc, hf, hw]
      split_ifs <;> ring
    have hhalf : 2 * ∑ i, ∑ j, (if A i j then f i j else 0) = ∑ i, ∑ j, f i j := by
      have hswap : ∑ i, ∑ j, (if A i j then f i j else 0) =
          ∑ i, ∑ j, (if A j i then f i j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hfsymm]
      rw [two_mul]
      nth_rewrite 2 [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hf]
      · have := hAtour i j hij
        by_cases h1 : A i j
        · have h2 : ¬ A j i := this.1 h1
          simp [h1, h2]
        · have h2 : A j i := by tauto
          simp [h1, h2]
    have hfull : ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j, w i j * ℓ i * (g i - g j) := by
      have e1 : ∑ i, ∑ j, f i j = ∑ i, ∑ j, w i j * ℓ i * (g i - g j) +
          ∑ i, ∑ j, w i j * ℓ j * (g j - g i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hf]; ring
      have e2 : ∑ i, ∑ j, w i j * ℓ j * (g j - g i) =
          ∑ i, ∑ j, w i j * ℓ i * (g i - g j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hwsymm]
      rw [e1, e2]; ring
    have hR : wInner p ℓ ((1 - P) *ᵥ g) = ∑ i, ∑ j, w i j * ℓ i * (g i - g j) := by
      unfold wInner
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrow : (1 - P) *ᵥ g = fun i => g i - ∑ j, P i j * g j := by
        funext i
        simp [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul]
      rw [hrow]
      simp only [hw]
      have : ∑ j, p i * P i j * ℓ i * (g i - g j) =
          p i * ℓ i * (g i * ∑ j, P i j - ∑ j, P i j * g j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [this, hP.2 i]; ring
    rw [hL, hR]
    linarith [hhalf, hfull]
