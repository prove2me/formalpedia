-- Prove2me | solution 1 for BreakingSample.Perturbed.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:16:10.655477+00:00
-- url     : https://prove2.me/submissions/a25acdff-c6e9-4d1d-9b8e-ac94cd45632d

import Mathlib
import Definitions.hex_f8.hex_69.Def_BreakingSample_Perturbed_Model
import Definitions.hex_0f.hex_9b.Def_BreakingSample_Perturbed_Absorbing

open BreakingSample.Perturbed

namespace BreakingSampleAux

open FoundationsML.ReinforcementLearning BreakingSample.Perturbed

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

theorem indTrans (P : S → A → S → ℝ) (π : S → A) (s s' : S) :
    InducedTransition (detPolicy π) P s s' = policyMatrix P π s s' := by
  unfold InducedTransition detPolicy policyMatrix
  simp

theorem indRew (r : S → A → ℝ) (π : S → A) (s : S) :
    InducedReward (detPolicy π) r s = policyReward r π s := by
  unfold InducedReward detPolicy policyReward
  simp

theorem occ (P : S → A → S → ℝ) (π : S → A) (s : S) :
    ∀ (t : ℕ) (s' : S), OccupationDist (detPolicy π) P s t s' = (policyMatrix P π ^ t) s s'
  | 0, s' => by
      show (if s' = s then (1 : ℝ) else 0) = _
      rw [pow_zero, Matrix.one_apply]
      by_cases h : s' = s
      · subst h; simp
      · simp [h, Ne.symm h]
  | t + 1, s' => by
      show (∑ x, OccupationDist (detPolicy π) P s t x * InducedTransition (detPolicy π) P x s') = _
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ => by rw [occ P π s t x, indTrans]

theorem value_eq (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : S → A) (s : S) :
    value P r γ π s =
      ∑' t : ℕ, γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) (policyReward r π)) s := by
  unfold value PolicyValue
  congr 1
  funext t
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun x _ => by rw [occ, indRew]

theorem stoch (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A) :
    ∀ t : ℕ, (∀ s s', 0 ≤ (policyMatrix P π ^ t) s s') ∧
      ∀ s, ∑ s', (policyMatrix P π ^ t) s s' = 1
  | 0 => by
      refine ⟨fun s s' => ?_, fun s => ?_⟩
      · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      · simp [Matrix.one_apply]
  | t + 1 => by
      obtain ⟨h0, h1⟩ := stoch P hP π t
      refine ⟨fun s s' => ?_, fun s => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (h0 s x) ((hP x (π x)).1 s')
      · simp only [pow_succ, Matrix.mul_apply]
        rw [Finset.sum_comm]
        have : ∀ x, ∑ s', (policyMatrix P π ^ t) s x * policyMatrix P π x s' =
            (policyMatrix P π ^ t) s x := fun x => by
          rw [← Finset.mul_sum]
          have := (hP x (π x)).2
          unfold policyMatrix
          rw [this, mul_one]
        simp only [this]
        exact h1 s

theorem mv_bound (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A) (v : S → ℝ) (B : ℝ)
    (hv : ∀ x, |v x| ≤ B) (t : ℕ) (s : S) :
    |(Matrix.mulVec (policyMatrix P π ^ t) v) s| ≤ B := by
  obtain ⟨h0, h1⟩ := stoch P hP π t
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ x, (policyMatrix P π ^ t) s x * v x|
      ≤ ∑ x, |(policyMatrix P π ^ t) s x * v x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (policyMatrix P π ^ t) s x * B := Finset.sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (h0 s x)]
        exact mul_le_mul_of_nonneg_left (hv x) (h0 s x)
    _ = B := by rw [← Finset.sum_mul, h1 s, one_mul]

theorem summ (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → A) (v : S → ℝ) (s : S) :
    Summable fun t : ℕ => γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) v) s := by
  have hB : ∀ x, |v x| ≤ ∑ y, |v y| := fun x =>
    Finset.single_le_sum (f := fun y => |v y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (∑ y, |v y|))
    fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  exact mul_le_mul_of_nonneg_left (mv_bound P hP π v _ hB t s) (pow_nonneg hγ₀ t)

theorem val_diff (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r r' : S → A → ℝ) (D : ℝ) (hD : ∀ s a, |r s a - r' s a| ≤ D) (π : S → A)
    (s : S) : |value P r γ π s - value P r' γ π s| ≤ D / (1 - γ) := by
  rw [value_eq, value_eq, ← Summable.tsum_sub (summ P hP γ hγ₀ hγ₁ π _ s)
    (summ P hP γ hγ₀ hγ₁ π _ s)]
  have hs : HasSum (fun t : ℕ => γ ^ t * D) (D / (1 - γ)) := by
    have := (hasSum_geometric_of_lt_one hγ₀ hγ₁).mul_right D
    rwa [inv_mul_eq_div] at this
  have := tsum_of_norm_bounded hs (f := fun t : ℕ =>
    γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) (policyReward r π)) s -
      γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) (policyReward r' π)) s) (fun t => by
    rw [← mul_sub, ← Pi.sub_apply, ← Matrix.mulVec_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg hγ₀ t)]
    exact mul_le_mul_of_nonneg_left (mv_bound P hP π _ D (fun x => hD x (π x)) t s)
      (pow_nonneg hγ₀ t))
  rwa [Real.norm_eq_abs] at this

theorem opt_diff [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r r' : S → A → ℝ) (D : ℝ) (hD : ∀ s a, |r s a - r' s a| ≤ D)
    (s : S) : |optValue P r γ s - optValue P r' γ s| ≤ D / (1 - γ) := by
  unfold optValue
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro π _
    have h := (abs_sub_le_iff.mp (val_diff P hP γ hγ₀ hγ₁ r r' D hD π s)).1
    have h2 := Finset.le_sup' (fun π : S → A => value P r' γ π s) (Finset.mem_univ π)
    linarith
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro π _
    have h := (abs_sub_le_iff.mp (val_diff P hP γ hγ₀ hγ₁ r r' D hD π s)).2
    have h2 := Finset.le_sup' (fun π : S → A => value P r γ π s) (Finset.mem_univ π)
    linarith

end BreakingSampleAux

namespace BreakingSampleAux

open FoundationsML.ReinforcementLearning BreakingSample.Perturbed

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

theorem absK (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (s : S) (a : A) :
    IsTransitionKernel (absorbKernel P s a) := by
  intro s₁ a₁
  unfold absorbKernel
  by_cases h : s₁ = s ∧ a₁ = a
  · simp only [if_pos h]
    exact ⟨fun s₂ => by split_ifs <;> norm_num, by simp⟩
  · simp only [if_neg h]
    exact hP s₁ a₁

theorem q_diff [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → A → ℝ) (s : S) (a : A) (u u' : ℝ) (s' : S) (a' : A) :
    |optQ (absorbKernel P s a) (absorbReward r s a u) γ s' a' -
      optQ (absorbKernel P s a) (absorbReward r s a u') γ s' a'| ≤ 1 / (1 - γ) * |u - u'| := by
  have hD : ∀ s₁ a₁, |absorbReward r s a u s₁ a₁ - absorbReward r s a u' s₁ a₁| ≤ |u - u'| := by
    intro s₁ a₁
    unfold absorbReward
    split_ifs
    · exact le_rfl
    · simp
  have hK := absK P hP s a
  have hopt := fun x => opt_diff (absorbKernel P s a) hK γ hγ₀ hγ₁ (absorbReward r s a u)
    (absorbReward r s a u') |u - u'| hD x
  have h1 : 0 < 1 - γ := by linarith
  unfold optQ
  have e : (absorbReward r s a u s' a' + γ * ∑ x, absorbKernel P s a s' a' x *
        optValue (absorbKernel P s a) (absorbReward r s a u) γ x) -
      (absorbReward r s a u' s' a' + γ * ∑ x, absorbKernel P s a s' a' x *
        optValue (absorbKernel P s a) (absorbReward r s a u') γ x) =
      (absorbReward r s a u s' a' - absorbReward r s a u' s' a') +
        γ * ∑ x, absorbKernel P s a s' a' x *
          (optValue (absorbKernel P s a) (absorbReward r s a u) γ x -
            optValue (absorbKernel P s a) (absorbReward r s a u') γ x) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  have hb : |∑ x, absorbKernel P s a s' a' x *
      (optValue (absorbKernel P s a) (absorbReward r s a u) γ x -
        optValue (absorbKernel P s a) (absorbReward r s a u') γ x)| ≤ |u - u'| / (1 - γ) := by
    calc _ ≤ ∑ x, |absorbKernel P s a s' a' x *
          (optValue (absorbKernel P s a) (absorbReward r s a u) γ x -
            optValue (absorbKernel P s a) (absorbReward r s a u') γ x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, absorbKernel P s a s' a' x * (|u - u'| / (1 - γ)) :=
          Finset.sum_le_sum fun x _ => by
            rw [abs_mul, abs_of_nonneg ((hK s' a').1 x)]
            exact mul_le_mul_of_nonneg_left (hopt x) ((hK s' a').1 x)
      _ = |u - u'| / (1 - γ) := by rw [← Finset.sum_mul, (hK s' a').2, one_mul]
  calc _ ≤ |absorbReward r s a u s' a' - absorbReward r s a u' s' a'| +
        |γ * ∑ x, absorbKernel P s a s' a' x *
          (optValue (absorbKernel P s a) (absorbReward r s a u) γ x -
            optValue (absorbKernel P s a) (absorbReward r s a u') γ x)| := abs_add_le _ _
    _ ≤ |u - u'| + γ * (|u - u'| / (1 - γ)) := by
        rw [abs_mul, abs_of_nonneg hγ₀]
        exact add_le_add (hD s' a') (mul_le_mul_of_nonneg_left hb hγ₀)
    _ = 1 / (1 - γ) * |u - u'| := by field_simp; ring

end BreakingSampleAux

namespace BreakingSampleAux

open FoundationsML.ReinforcementLearning BreakingSample.Perturbed

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

theorem bell (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) (s : S) :
    value P r γ π s = r s (π s) + γ * ∑ x, P s (π s) x * value P r γ π x := by
  have hsum := summ P hP γ hγ₀ hγ₁ π (policyReward r π)
  rw [value_eq, (hsum s).tsum_eq_zero_add]
  have h0 : γ ^ 0 * (Matrix.mulVec (policyMatrix P π ^ 0) (policyReward r π)) s = r s (π s) := by
    simp [policyReward]
  rw [h0]
  congr 1
  have hstep : ∀ t : ℕ, γ ^ (t + 1) * (Matrix.mulVec (policyMatrix P π ^ (t + 1))
      (policyReward r π)) s =
      ∑ x, γ * (P s (π s) x *
        (γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) (policyReward r π)) x)) := by
    intro t
    rw [pow_succ' (policyMatrix P π), ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by unfold policyMatrix; ring
  simp only [hstep]
  rw [Summable.tsum_finsetSum (fun x _ => ((hsum x).mul_left _).mul_left _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tsum_mul_left, tsum_mul_left, value_eq]

theorem cmp (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → A) (x : S → ℝ) (h : ∀ s, γ * ∑ y, P s (π s) y * x y ≤ x s) : ∀ s, 0 ≤ x s := by
  intro s
  haveI : Nonempty S := ⟨s⟩
  obtain ⟨s₀, -, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have h1 : x s₀ ≤ ∑ y, P s₀ (π s₀) y * x y := by
    calc x s₀ = ∑ y, P s₀ (π s₀) y * x s₀ := by rw [← Finset.sum_mul, (hP s₀ (π s₀)).2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hmin y (Finset.mem_univ y)) ((hP s₀ (π s₀)).1 y)
  have h2 := h s₀
  have h3 : γ * x s₀ ≤ x s₀ := le_trans (mul_le_mul_of_nonneg_left h1 hγ₀) h2
  have h4 : 0 ≤ x s₀ := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  exact le_trans h4 (hmin s (Finset.mem_univ s))

theorem upper (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) (W : S → ℝ)
    (h : ∀ s, r s (π s) + γ * ∑ y, P s (π s) y * W y ≤ W s) : ∀ s, value P r γ π s ≤ W s := by
  intro s
  have := cmp P hP γ hγ₀ hγ₁ π (fun y => W y - value P r γ π y) (fun s => by
    have hb := bell P hP r γ hγ₀ hγ₁ π s
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith [h s]) s
  linarith

theorem lower (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) (W : S → ℝ)
    (h : ∀ s, W s ≤ r s (π s) + γ * ∑ y, P s (π s) y * W y) : ∀ s, W s ≤ value P r γ π s := by
  intro s
  have := cmp P hP γ hγ₀ hγ₁ π (fun y => value P r γ π y - W y) (fun s => by
    have hb := bell P hP r γ hγ₀ hγ₁ π s
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith [h s]) s
  linarith

theorem exist [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ π₀ : S → A, ∀ s a, r s a + γ * ∑ y, P s a y * value P r γ π₀ y ≤ value P r γ π₀ s := by
  obtain ⟨π₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (S → A))
    (fun π => ∑ s, value P r γ π s) Finset.univ_nonempty
  refine ⟨π₀, ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨s₀, a₀, hlt⟩ := hcon
  have hle : ∀ s, value P r γ π₀ s ≤ value P r γ (Function.update π₀ s₀ a₀) s :=
    lower P hP r γ hγ₀ hγ₁ (Function.update π₀ s₀ a₀) (value P r γ π₀) (fun s => by
      by_cases hs : s = s₀
      · subst hs
        rw [Function.update_self]
        exact hlt.le
      · rw [Function.update_of_ne hs]
        exact (bell P hP r γ hγ₀ hγ₁ π₀ s).le)
  have hstrict : value P r γ π₀ s₀ < value P r γ (Function.update π₀ s₀ a₀) s₀ := by
    have hb := bell P hP r γ hγ₀ hγ₁ (Function.update π₀ s₀ a₀) s₀
    rw [Function.update_self] at hb
    have hmono : ∑ y, P s₀ a₀ y * value P r γ π₀ y ≤
        ∑ y, P s₀ a₀ y * value P r γ (Function.update π₀ s₀ a₀) y :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hle y) ((hP s₀ a₀).1 y)
    have := mul_le_mul_of_nonneg_left hmono hγ₀
    linarith
  have hsum : ∑ s, value P r γ π₀ s < ∑ s, value P r γ (Function.update π₀ s₀ a₀) s :=
    Finset.sum_lt_sum (fun s _ => hle s) ⟨s₀, Finset.mem_univ _, hstrict⟩
  exact absurd (hmax (Function.update π₀ s₀ a₀) (Finset.mem_univ _)) (not_le.mpr hsum)

theorem char [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (W : S → ℝ) (π₀ : S → A)
    (h1 : ∀ s a, r s a + γ * ∑ y, P s a y * W y ≤ W s)
    (h2 : ∀ s, W s = r s (π₀ s) + γ * ∑ y, P s (π₀ s) y * W y) :
    ∀ s, optValue P r γ s = W s := by
  intro s
  unfold optValue
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun π _ =>
      upper P hP r γ hγ₀ hγ₁ π W (fun s => h1 s (π s)) s
  · exact le_trans (lower P hP r γ hγ₀ hγ₁ π₀ W (fun s => (h2 s).le) s)
      (Finset.le_sup' (fun π : S → A => value P r γ π s) (Finset.mem_univ π₀))

theorem exist2 [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ π₀ : S → A, (∀ s a, r s a + γ * ∑ y, P s a y * optValue P r γ y ≤ optValue P r γ s) ∧
      ∀ s, optValue P r γ s = r s (π₀ s) + γ * ∑ y, P s (π₀ s) y * optValue P r γ y := by
  obtain ⟨π₀, hex⟩ := exist P hP r γ hγ₀ hγ₁
  have hW : optValue P r γ = value P r γ π₀ :=
    funext (char P hP r γ hγ₀ hγ₁ (value P r γ π₀) π₀ hex (bell P hP r γ hγ₀ hγ₁ π₀))
  rw [hW]
  exact ⟨π₀, hex, bell P hP r γ hγ₀ hγ₁ π₀⟩

theorem lemma3 [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optQ (absorbKernel P s a) (absorbReward r s a
        (r s a + γ * (∑ s', P s a s' * optValue P r γ s') - γ * optValue P r γ s)) γ =
        optQ P r γ ∧
      optValue (absorbKernel P s a) (absorbReward r s a
        (r s a + γ * (∑ s', P s a s' * optValue P r γ s') - γ * optValue P r γ s)) γ =
        optValue P r γ := by
  obtain ⟨π₀, h1, h2⟩ := exist2 P hP r γ hγ₀ hγ₁
  have key : ∀ s₁ a₁, absorbReward r s a
        (r s a + γ * (∑ s', P s a s' * optValue P r γ s') - γ * optValue P r γ s) s₁ a₁ +
        γ * ∑ y, absorbKernel P s a s₁ a₁ y * optValue P r γ y =
      r s₁ a₁ + γ * ∑ y, P s₁ a₁ y * optValue P r γ y := by
    intro s₁ a₁
    unfold absorbKernel absorbReward
    by_cases h : s₁ = s ∧ a₁ = a
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, if_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ]
      ring
    · simp only [if_neg h]
  have hV : optValue (absorbKernel P s a) (absorbReward r s a
      (r s a + γ * (∑ s', P s a s' * optValue P r γ s') - γ * optValue P r γ s)) γ =
      optValue P r γ :=
    funext (char (absorbKernel P s a) (absK P hP s a) _ γ hγ₀ hγ₁ (optValue P r γ) π₀
      (fun s₁ a₁ => by rw [key]; exact h1 s₁ a₁) (fun s₁ => by rw [key]; exact h2 s₁))
  refine ⟨?_, hV⟩
  funext s₁ a₁
  unfold optQ
  rw [hV]
  exact key s₁ a₁

end BreakingSampleAux

namespace BreakingSampleAux

open FoundationsML.ReinforcementLearning BreakingSample.Perturbed

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

theorem optQ_le [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optQ P r γ s a ≤ optValue P r γ s := by
  obtain ⟨π₀, h1, -⟩ := exist2 P hP r γ hγ₀ hγ₁
  exact h1 s a

theorem opt_iff [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) :
    IsOptimal P r γ π ↔ ∀ s, optQ P r γ s (π s) = optValue P r γ s := by
  constructor
  · intro h s
    have hv : value P r γ π = optValue P r γ := funext h
    have := bell P hP r γ hγ₀ hγ₁ π s
    rw [hv] at this
    exact this.symm
  · intro h s
    apply le_antisymm
    · exact Finset.le_sup' (fun π : S → A => value P r γ π s) (Finset.mem_univ π)
    · exact lower P hP r γ hγ₀ hγ₁ π (optValue P r γ) (fun s => (h s).symm.le) s

theorem sep_unique [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P)
    (r : S → A → ℝ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a₀ : S → A)
    (hsep : ∀ s a, a ≠ a₀ s → optQ P r γ s a < optQ P r γ s (a₀ s)) (π : S → A) :
    IsOptimal P r γ π ↔ π = a₀ := by
  have hfwd : ∀ π' : S → A, IsOptimal P r γ π' → π' = a₀ := by
    intro π' h
    rw [opt_iff P hP r γ hγ₀ hγ₁] at h
    funext s
    by_contra hne
    have h1 := hsep s (π' s) hne
    have h2 := optQ_le P hP r γ hγ₀ hγ₁ s (a₀ s)
    linarith [h s]
  constructor
  · exact hfwd π
  · rintro rfl
    obtain ⟨π₀, -, h2⟩ := exist2 P hP r γ hγ₀ hγ₁
    have hopt : IsOptimal P r γ π₀ := (opt_iff P hP r γ hγ₀ hγ₁ π₀).mpr (fun s => (h2 s).symm)
    rw [← hfwd π₀ hopt]
    exact hopt

theorem val_range (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ)
    (hr : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) (s : S) :
    0 ≤ value P r γ π s ∧ value P r γ π s ≤ 1 / (1 - γ) := by
  constructor
  · exact lower P hP r γ hγ₀ hγ₁ π (fun _ => 0) (fun s => by simp; exact (hr s (π s)).1) s
  · exact upper P hP r γ hγ₀ hγ₁ π (fun _ => 1 / (1 - γ)) (fun s => by
      rw [← Finset.sum_mul, (hP s (π s)).2, one_mul]
      have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
      have : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp; ring
      linarith [(hr s (π s)).2]) s

theorem opt_range [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ)
    (hr : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    0 ≤ optValue P r γ s ∧ optValue P r γ s ≤ 1 / (1 - γ) := by
  unfold optValue
  constructor
  · obtain ⟨π⟩ : Nonempty (S → A) := inferInstance
    exact le_trans (val_range P hP r hr γ hγ₀ hγ₁ π s).1
      (Finset.le_sup' (fun π : S → A => value P r γ π s) (Finset.mem_univ π))
  · exact Finset.sup'_le _ _ fun π _ => (val_range P hP r hr γ hγ₀ hγ₁ π s).2

theorem round (u ε T : ℝ) (hε : 0 < ε) (hu : |u| < T) :
    ∃ k : ℤ, |(k : ℝ)| * ε < T ∧ |(k : ℝ) * ε - u| ≤ ε := by
  have key : ∀ v : ℝ, 0 ≤ v → v < T → ∃ k : ℤ, |(k : ℝ)| * ε < T ∧ |(k : ℝ) * ε - v| ≤ ε := by
    intro v hv hvT
    refine ⟨⌊v / ε⌋, ?_, ?_⟩
    · have h1 : (0 : ℝ) ≤ ⌊v / ε⌋ := by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hv hε.le)
      rw [abs_of_nonneg h1]
      have := Int.floor_le (v / ε)
      have h2 : (⌊v / ε⌋ : ℝ) * ε ≤ v := by rwa [le_div_iff₀ hε] at this
      linarith
    · have h1 := Int.floor_le (v / ε)
      have h2 := Int.lt_floor_add_one (v / ε)
      rw [le_div_iff₀ hε] at h1
      rw [div_lt_iff₀ hε] at h2
      rw [abs_le]
      constructor <;> nlinarith
  rcases le_total 0 u with h | h
  · exact key u h (by rwa [abs_of_nonneg h] at hu)
  · obtain ⟨k, hk1, hk2⟩ := key (-u) (by linarith) (by rwa [abs_of_nonpos h] at hu)
    refine ⟨-k, ?_, ?_⟩
    · push_cast
      rwa [abs_neg]
    · push_cast
      have : -(k : ℝ) * ε - u = -((k : ℝ) * ε - -u) := by ring
      rwa [this, abs_neg]

end BreakingSampleAux

theorem solution {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    (Phat : S → A → S → ℝ) (r : S → A → ℝ) (γ ω : ℝ) (hM : IsDiscountedMDP Phat r γ)
    (hω : 0 < ω) (hSep : IsSeparated Phat r γ ω) :
    ∀ s a, ∃ u₀ ∈ epsNet γ ((1 - γ) * ω / 4), ∀ π : S → A, IsOptimal Phat r γ π →
      IsOptimal (absorbKernel Phat s a) (absorbReward r s a u₀) γ π ∧
      ∀ π' : S → A, IsOptimal (absorbKernel Phat s a) (absorbReward r s a u₀) γ π' → π' = π := by
  open BreakingSampleAux in
  intro s a
  obtain ⟨hP, hr, hγpos, hγ₁, -, -⟩ := hM
  have hγ₀ : 0 ≤ γ := hγpos.le
  have h1γ : 0 < 1 - γ := by linarith
  choose a₀ ha₀ using hSep
  have hε : 0 < (1 - γ) * ω / 4 := by positivity
  have hVs := opt_range Phat hP r hr γ hγ₀ hγ₁ s
  have hQle := optQ_le Phat hP r γ hγ₀ hγ₁ s a
  have hQ0 : 0 ≤ optQ Phat r γ s a := by
    unfold optQ
    have : 0 ≤ ∑ s', Phat s a s' * optValue Phat r γ s' := Finset.sum_nonneg fun s' _ =>
      mul_nonneg ((hP s a).1 s') (opt_range Phat hP r hr γ hγ₀ hγ₁ s').1
    nlinarith [(hr s a).1]
  have hone : 1 < 1 / (1 - γ) := by rw [lt_div_iff₀ h1γ]; linarith
  have hγV : γ * optValue Phat r γ s ≤ γ * (1 / (1 - γ)) :=
    mul_le_mul_of_nonneg_left hVs.2 hγ₀
  have hγ1 : γ * (1 / (1 - γ)) < 1 / (1 - γ) := by
    have : 0 < 1 / (1 - γ) := by positivity
    nlinarith
  have hV1 : (1 - γ) * optValue Phat r γ s ≤ 1 := by
    calc (1 - γ) * optValue Phat r γ s ≤ (1 - γ) * (1 / (1 - γ)) :=
          mul_le_mul_of_nonneg_left hVs.2 h1γ.le
      _ = 1 := by field_simp
  have hustar : |r s a + γ * (∑ s', Phat s a s' * optValue Phat r γ s') -
      γ * optValue Phat r γ s| < 1 / (1 - γ) := by
    have e : r s a + γ * (∑ s', Phat s a s' * optValue Phat r γ s') = optQ Phat r γ s a := rfl
    rw [e, abs_lt]
    constructor
    · nlinarith [hVs.1]
    · nlinarith [hVs.1]
  obtain ⟨k, hk1, hk2⟩ := round _ _ _ hε hustar
  refine ⟨(k : ℝ) * ((1 - γ) * ω / 4), ⟨k, rfl, hk1⟩, ?_⟩
  obtain ⟨hQeq, -⟩ := lemma3 Phat hP r γ hγ₀ hγ₁ s a
  have hclose : ∀ x b, |optQ (absorbKernel Phat s a)
      (absorbReward r s a ((k : ℝ) * ((1 - γ) * ω / 4))) γ x b - optQ Phat r γ x b| ≤ ω / 4 := by
    intro x b
    have h := q_diff Phat hP γ hγ₀ hγ₁ r s a ((k : ℝ) * ((1 - γ) * ω / 4))
      (r s a + γ * (∑ s', Phat s a s' * optValue Phat r γ s') - γ * optValue Phat r γ s) x b
    rw [hQeq] at h
    refine le_trans h ?_
    calc 1 / (1 - γ) * |(k : ℝ) * ((1 - γ) * ω / 4) - (r s a +
          γ * (∑ s', Phat s a s' * optValue Phat r γ s') - γ * optValue Phat r γ s)|
        ≤ 1 / (1 - γ) * ((1 - γ) * ω / 4) := mul_le_mul_of_nonneg_left hk2 (by positivity)
      _ = ω / 4 := by field_simp
  have hK := absK Phat hP s a
  have hsep0 : ∀ x b, b ≠ a₀ x → optQ Phat r γ x b < optQ Phat r γ x (a₀ x) := fun x b hb => by
    linarith [ha₀ x b hb]
  have hsep1 : ∀ x b, b ≠ a₀ x →
      optQ (absorbKernel Phat s a) (absorbReward r s a ((k : ℝ) * ((1 - γ) * ω / 4))) γ x b <
      optQ (absorbKernel Phat s a) (absorbReward r s a ((k : ℝ) * ((1 - γ) * ω / 4))) γ x
        (a₀ x) := fun x b hb => by
    have h1 := abs_le.mp (hclose x b)
    have h2 := abs_le.mp (hclose x (a₀ x))
    linarith [ha₀ x b hb]
  intro π hπ
  have hπa : π = a₀ := (sep_unique Phat hP r γ hγ₀ hγ₁ a₀ hsep0 π).mp hπ
  subst hπa
  exact ⟨(sep_unique _ hK _ γ hγ₀ hγ₁ π hsep1 π).mpr rfl,
    fun π' h => (sep_unique _ hK _ γ hγ₀ hγ₁ π hsep1 π').mp h⟩
