-- Prove2me | solution 1 for CyclicForrelation.Even.biased_fixed_queries_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:18:04.641838+00:00
-- url     : https://prove2.me/submissions/7d369649-2a8c-4b53-8996-6def26b7bb94

import Theorems.hex_70.hex_46.Thm_CyclicForrelation_Even_collision_count_bound
import Theorems.hex_8e.hex_0b.Thm_CyclicForrelation_Even_biased_mean_chebyshev
import Theorems.hex_72.hex_e8.Thm_CyclicForrelation_Even_planted_trace_mean
import Theorems.hex_8e.hex_f5.Thm_CyclicForrelation_Even_biased_test_bound

namespace CyclicForrelation.Even.Aux_bfqb

open CyclicForrelation.Even

/-- Pointwise split of the success indicator. -/
theorem split_indicator (w a T ε : ℝ) (hw : 0 ≤ w) (hε : 0 < ε) (σ : Bool) :
    w * (if |a - T| ≤ ε then (1 : ℝ) else 0) ≤
      w * (if signValue σ * T < 2 * ε then (1 : ℝ) else 0) +
        w * (if decide (a < 0) = σ then (1 : ℝ) else 0) := by
  by_cases hs : |a - T| ≤ ε
  · rw [if_pos hs]
    by_cases hc : signValue σ * T < 2 * ε
    · rw [if_pos hc]
      have : 0 ≤ w * (if decide (a < 0) = σ then (1 : ℝ) else 0) := by
        apply mul_nonneg hw; split_ifs <;> norm_num
      linarith
    · rw [if_neg hc]
      push Not at hc
      have hab := abs_le.mp hs
      have htest : decide (a < 0) = σ := by
        cases σ with
        | false =>
          simp only [signValue] at hc
          norm_num at hc
          simp only [decide_eq_false_iff_not, not_lt]
          linarith
        | true =>
          simp only [signValue] at hc
          norm_num at hc
          simp only [decide_eq_true_eq]
          linarith
      rw [if_pos htest]
      linarith
  · rw [if_neg hs, mul_zero]
    apply add_nonneg <;> apply mul_nonneg hw <;> split_ifs <;> norm_num

theorem weight_nonneg (ε : ℝ) (hε : 0 ≤ ε) (hε4 : 4 * ε ≤ 1) (σ b : Bool) :
    0 ≤ (1 + 4 * ε * signValue σ * signValue b) / 2 := by
  cases σ <;> cases b <;> simp only [signValue] <;> norm_num <;> linarith

theorem card_shifts (n m : ℕ) :
    (Fintype.card (Fin (m - 1) → Cube n) : ℝ) = (cubeSize n : ℝ) ^ (m - 1) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  simp [cubeSize]

end CyclicForrelation.Even.Aux_bfqb

open CyclicForrelation.Even CyclicForrelation.Even.Aux_bfqb

theorem solution (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 8) (hεN : 3 ≤ (cubeSize n : ℝ) * ε ^ 2) (q : ℕ)
    (L : List (Fin (2 * m) × Cube n)) (hL : L.length ≤ q) (g : List Bool → ℝ) :
    ∑ ω : (Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool) × (Cube n → Bool) × Bool,
      (∏ y, (1 + 4 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2) *
        (if |g (L.map (fun p => plantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)) -
            cyclicTrace (plantedTuple ω.1 ω.2.1 ω.2.2.1)| ≤ ε then 1 else 0) ≤
      (7 / 12 + 2 * ε * Real.sqrt (((q : ℝ) / m) ^ m / (cubeSize n : ℝ) ^ (m - 1))) *
        (2 * (Fintype.card ((Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool)) : ℝ)) := by
  classical
  have hε4 : 4 * ε ≤ 1 := by linarith
  have hNpos : (0 : ℝ) < (cubeSize n : ℝ) := by
    have h : 0 < cubeSize n := by unfold cubeSize; positivity
    exact_mod_cast h
  have hw : ∀ (B : Cube n → Bool) (σ : Bool),
      0 ≤ ∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2 := fun B σ =>
    Finset.prod_nonneg (fun y _ => weight_nonneg ε hε.le hε4 σ (B y))
  -- Step 1: pointwise split.
  have step1 : ∑ ω : (Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool) × (Cube n → Bool) × Bool,
      (∏ y, (1 + 4 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2) *
        (if |g (L.map (fun p => plantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)) -
            cyclicTrace (plantedTuple ω.1 ω.2.1 ω.2.2.1)| ≤ ε then 1 else 0) ≤
      ∑ ω : (Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool) × (Cube n → Bool) × Bool,
      ((∏ y, (1 + 4 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2) *
        (if signValue ω.2.2.2 * ((∑ y, signValue (ω.2.2.1 y)) / (cubeSize n : ℝ)) < 2 * ε
          then (1 : ℝ) else 0) +
      (∏ y, (1 + 4 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2) *
        (if decide (g (L.map (fun p => plantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)) < 0) = ω.2.2.2
          then (1 : ℝ) else 0)) := by
    apply Finset.sum_le_sum
    intro ω _
    have h := split_indicator (∏ y, (1 + 4 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2)
      (g (L.map (fun p => plantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)))
      (cyclicTrace (plantedTuple ω.1 ω.2.1 ω.2.2.1)) ε (hw _ _) hε ω.2.2.2
    rw [planted_trace_mean n m hm ω.1 ω.2.1 ω.2.2.1] at h ⊢
    exact h
  refine step1.trans ?_
  rw [Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  -- Step 2: Chebyshev part.
  set N : ℝ := (cubeSize n : ℝ) with hN
  set cT : ℝ := (Fintype.card (Fin (m - 1) → Cube n) : ℝ) with hcT
  set cA : ℝ := (Fintype.card (Fin (m - 1) → Cube n → Bool) : ℝ) with hcA
  have hcheb : ∀ (t : Fin (m - 1) → Cube n) (A : Fin (m - 1) → Cube n → Bool),
      ∑ B : Cube n → Bool, ∑ σ : Bool,
        (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
          (if signValue σ * ((∑ y, signValue (B y)) / N) < 2 * ε then (1 : ℝ) else 0) ≤
        2 / 12 := by
    intro t A
    rw [Finset.sum_comm]
    have h12 : 1 / (4 * N * ε ^ 2) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have := Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) (fun σ _ =>
      (biased_mean_chebyshev n ε hε hε4 σ).trans h12)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul] at this
    linarith
  have hchebSum : ∑ t : Fin (m - 1) → Cube n, ∑ A : Fin (m - 1) → Cube n → Bool,
      ∑ B : Cube n → Bool, ∑ σ : Bool,
        (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
          (if signValue σ * ((∑ y, signValue (B y)) / N) < 2 * ε then (1 : ℝ) else 0) ≤
        cT * (cA * (2 / 12)) := by
    refine (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun A _ => hcheb t A).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_refl _
  -- Step 3: test part.
  have htest : ∀ t : Fin (m - 1) → Cube n,
      ∑ A : Fin (m - 1) → Cube n → Bool, ∑ B : Cube n → Bool, ∑ σ : Bool,
        (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
          (if decide (g (L.map (fun p => plantedTuple t A B p.1 p.2)) < 0) = σ
            then (1 : ℝ) else 0) ≤
        (1 + 4 * ε * Real.sqrt ((((Finset.univ.filter (fun y : Cube n =>
          (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
          ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ))) * cA :=
    fun t => biased_test_bound n m hm ε hε.le hε4 L t (fun a => decide (g a < 0))
  have htestSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m - 1) → Cube n)))
    (fun t _ => htest t)
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at htestSum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at htestSum
  -- Cauchy–Schwarz on Σ_t √M_t.
  set X : ℝ := ((q : ℝ) / m) ^ m with hX
  have hX0 : 0 ≤ X := by positivity
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin (m - 1) → Cube n))
    (f := fun _ => (1 : ℝ))
    (g := fun t => ((((Finset.univ.filter (fun y : Cube n =>
          (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
          ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ)))
    (fun _ => zero_le_one) (fun t => Nat.cast_nonneg _)
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hcs
  have hcoll := collision_count_bound n m hm q L hL
  have hsq : Real.sqrt (∑ t : Fin (m - 1) → Cube n, ((((Finset.univ.filter (fun y : Cube n =>
          (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
          ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ)))
      ≤ Real.sqrt X := Real.sqrt_le_sqrt hcoll
  have hcTpos : 0 < cT := by rw [hcT]; exact_mod_cast Fintype.card_pos
  have hcApos : 0 < cA := by rw [hcA]; exact_mod_cast Fintype.card_pos
  have hcTN : cT = N ^ (m - 1) := card_shifts n m
  -- √cT · √X = cT · √(X / cT)
  have hkey : Real.sqrt cT * Real.sqrt X = cT * Real.sqrt (X / N ^ (m - 1)) := by
    rw [← hcTN, Real.sqrt_div' X hcTpos.le]
    have hs := Real.mul_self_sqrt hcTpos.le
    have hspos : 0 < Real.sqrt cT := Real.sqrt_pos.mpr hcTpos
    rw [mul_div_assoc', eq_div_iff hspos.ne']
    linear_combination (Real.sqrt X) * hs
  have hcard : (Fintype.card ((Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool)) : ℝ) =
      cT * cA := by rw [Fintype.card_prod]; push_cast; rfl
  rw [hcard]
  have hS0 : 0 ≤ Real.sqrt (X / N ^ (m - 1)) := Real.sqrt_nonneg _
  have hfin : ∑ t : Fin (m - 1) → Cube n, Real.sqrt ((((Finset.univ.filter (fun y : Cube n =>
          (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
          ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ))
      ≤ cT * Real.sqrt (X / N ^ (m - 1)) := by
    rw [← hkey]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
  have h4 : 4 * ε * (∑ t : Fin (m - 1) → Cube n, Real.sqrt ((((Finset.univ.filter (fun y : Cube n =>
          (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
          ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ)))
      * cA ≤ 4 * ε * (cT * Real.sqrt (X / N ^ (m - 1))) * cA := by
    apply mul_le_mul_of_nonneg_right _ hcApos.le
    exact mul_le_mul_of_nonneg_left hfin (by linarith)
  rw [← hcT] at htestSum
  nlinarith [hchebSum, htestSum, h4]
