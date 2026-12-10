-- Prove2me | solution 1 for SymQStab.Half.endpointOne
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T01:56:48.658599+00:00
-- url     : https://prove2.me/submissions/e461520a-10cf-47ee-bc93-01afd38db8c1

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution : HalfEndpointOne := by 
  intro N f ρ hbal hbdd hρ
  unfold IsBounded at hbdd
  have habs : |ρ| = 1 := hρ
  have hDge : ∀ t : ℝ, 1 ≤ D t := by
    intro t
    have hsn : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg (1 - t ^ 2)
    have hA : 0 ≤ 1 + Real.sqrt (1 - t ^ 2) := by linarith
    have hiff : (1 : ℝ) ≤ Real.sqrt (1 + Real.sqrt (1 - t ^ 2)) ↔
        (1 : ℝ) ^ 2 ≤ 1 + Real.sqrt (1 - t ^ 2) := Real.le_sqrt (by norm_num) hA
    have : (1 : ℝ) ≤ Real.sqrt (1 + Real.sqrt (1 - t ^ 2)) := hiff.mpr (by linarith)
    simpa [D] using this
  have hDabs : D |ρ| = 1 := by
    have h : |ρ| = 1 := habs
    rw [h]
    norm_num [D]
  have hkone : ∀ (x y : Fin N → Bool),
      noiseKernel (N := N) 1 x y = if x = y then 1 else 0 := by
    intro x y
    have hstep : ∀ i : Fin N,
        (if x i = y i then (1 + 1) / 2 else (1 - 1) / 2 : ℝ) = if x i = y i then 1 else 0 := by
      intro i
      split_ifs <;> norm_num
    have hprod : noiseKernel (N := N) 1 x y
        = ∏ i : Fin N, (if x i = y i then (1 : ℝ) else 0) := by
      unfold noiseKernel
      refine Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl ?_
      intro i _
      exact hstep i
    rw [hprod]
    by_cases h : x = y
    · subst h
      have h1 : (∏ i : Fin N, (if x i = x i then (1 : ℝ) else 0)) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        simp
      rw [h1]
      simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin N, x i ≠ y i := by
        by_contra hc
        push Not at hc
        exact h (funext (fun i => hc i))
      have hz : (∏ i : Fin N, (if x i = y i then (1 : ℝ) else 0)) = 0 := by
        rw [Finset.prod_eq_zero (s := (Finset.univ : Finset (Fin N)))
          (f := fun j => if x j = y j then (1 : ℝ) else 0) (Finset.mem_univ i) (by simp [hi])]
      rw [hz]
      simp [h]
  have hkneg : ∀ (x y : Fin N → Bool),
      noiseKernel (N := N) (-1) x y = if y = (fun i => !(x i)) then 1 else 0 := by
    intro x y
    have hstep : ∀ i : Fin N,
        (if x i = y i then (1 + (-1)) / 2 else (1 - (-1)) / 2 : ℝ) = if x i = y i then 0 else 1 := by
      intro i
      split_ifs <;> norm_num
    have hprod : noiseKernel (N := N) (-1) x y
        = ∏ i : Fin N, (if x i = y i then (0 : ℝ) else 1) := by
      unfold noiseKernel
      refine Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl ?_
      intro i _
      exact hstep i
    rw [hprod]
    by_cases h : y = (fun i => !(x i))
    · subst h
      have h1 : (∏ j : Fin N, (if x j = !(x j) then (0 : ℝ) else 1)) = 1 := by
        apply Finset.prod_eq_one
        intro j _
        cases hj : x j <;> simp [hj]
      rw [h1]
      simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin N, y i ≠ !(x i) := by
        by_contra hc
        push Not at hc
        exact h (funext (fun i => hc i))
      have hxy : x i = y i := by
        by_contra hc
        have hne : y i = !(x i) := by
          cases hxi : x i <;> cases hyi : y i <;> simp_all
        exact absurd hne hi
      have hz : (∏ j : Fin N, (if x j = y j then (0 : ℝ) else 1)) = 0 := by
        rw [Finset.prod_eq_zero (s := (Finset.univ : Finset (Fin N)))
          (f := fun j => if x j = y j then (0 : ℝ) else 1) (Finset.mem_univ i) (by simp [hxy])]
      rw [hz]
      simp [h]
  have hρcases : ρ = 1 ∨ ρ = -1 := by
    by_cases hnonneg : 0 ≤ ρ
    · left
      have h1 : |ρ| = ρ := abs_of_nonneg hnonneg
      rw [h1] at habs
      exact habs
    · right
      have hneg : ρ < 0 := lt_of_not_ge hnonneg
      have h1 : |ρ| = -ρ := abs_of_neg hneg
      rw [h1] at habs
      linarith
  have hsum : (∑ x : Fin N → Bool, D (noiseOp (N := N) ρ f x)) = ∑ x : Fin N → Bool, D (f x) := by
    rcases hρcases with h1 | h2
    · subst h1
      have hop : ∀ x : Fin N → Bool, noiseOp (N := N) 1 f x = f x := by
        intro x
        unfold noiseOp
        simp_rw [hkone]
        have h3 := Finset.sum_eq_single_of_mem (s := (Finset.univ : Finset (Fin N → Bool)))
          (f := fun y => (if x = y then (1 : ℝ) else 0) * f y) x (Finset.mem_univ x)
          (fun y hy hne => by
            have hne' : x ≠ y := Ne.symm hne
            by_cases h : x = y
            · exact False.elim (absurd h hne')
            · simp [h])
        rw [h3]
        simp
      simp_rw [hop]
    · subst h2
      let cpl : (Fin N → Bool) → (Fin N → Bool) := fun x => fun i => !(x i)
      have hbi : Function.Bijective cpl := by
        refine ⟨?_, ?_⟩
        · intro x y hxy
          funext i
          have h := congrFun hxy i
          cases hxi : x i <;> cases hyi : y i <;> simp [cpl, hxi, hyi] at h ⊢
        · intro x
          refine ⟨cpl x, ?_⟩
          funext i
          simp [cpl]
      have hop : ∀ x : Fin N → Bool, noiseOp (N := N) (-1) f x = f (cpl x) := by
        intro x
        have heq : cpl x = fun i => !(x i) := by rfl
        unfold noiseOp
        simp_rw [hkneg]
        have h3 := Finset.sum_eq_single_of_mem (s := (Finset.univ : Finset (Fin N → Bool)))
          (f := fun y => (if y = (fun i => !(x i)) then (1 : ℝ) else 0) * f y)
          (fun i => !(x i)) (Finset.mem_univ _)
          (fun y hy hne => by
            by_cases h : y = (fun i => !(x i))
            · exact False.elim (absurd h hne)
            · simp [h])
        rw [h3]
        simp [heq]
      simp_rw [hop]
      exact Fintype.sum_bijective cpl hbi (fun x => D (f (cpl x))) (fun y => D (f y))
        (fun x => rfl)
  have hsum1 : (∑ x : Fin N → Bool, (1 : ℝ)) = (2 : ℝ) ^ N := by
    have hcard : Fintype.card (Fin N → Bool) = 2 ^ N := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc (∑ x : Fin N → Bool, (1 : ℝ)) = (Fintype.card (Fin N → Bool) : ℕ) • (1 : ℝ) := by
          rw [Finset.sum_const]
          simp
      _ = ((2 : ℕ) ^ N : ℝ) * (1 : ℝ) := by rw [hcard]; simp
      _ = (2 : ℝ) ^ N := by norm_num
  have hsumle : (2 : ℝ) ^ N ≤ ∑ x : Fin N → Bool, D (f x) := by
    have h2 : (∑ x : Fin N → Bool, (1 : ℝ)) ≤ ∑ x : Fin N → Bool, D (f x) :=
      Finset.sum_le_sum (fun x _ => hDge (f x))
    rw [hsum1] at h2
    exact h2
  have hdef : deficit (N := N) ρ f = (∑ x : Fin N → Bool, D (f x)) / 2 ^ N - 1 := by
    unfold deficit expect
    rw [hsum, hDabs]
  constructor
  · have hpos : (0 : ℝ) < 2 ^ N := by positivity
    rw [hdef]
    have hq : 1 ≤ (∑ x : Fin N → Bool, D (f x)) / 2 ^ N := by
      have h2 : (1 : ℝ) * 2 ^ N ≤ ∑ x : Fin N → Bool, D (f x) := by linarith
      exact (le_div_iff₀ hpos).mpr h2
    linarith
  · constructor
    · intro hz
      rw [hdef] at hz
      have hq : (∑ x : Fin N → Bool, D (f x)) / 2 ^ N = 1 := by linarith
      have hz' : (∑ x : Fin N → Bool, D (f x)) = 2 ^ N := by
        have h2 : (∑ x : Fin N → Bool, D (f x)) = 1 * 2 ^ N := by
          exact (div_eq_iff (by positivity : (2 : ℝ) ^ N ≠ 0)).mp hq
        linarith
      have hsub : (∑ x : Fin N → Bool, (D (f x) - 1)) = 0 := by
        have hdiff : (∑ x : Fin N → Bool, (D (f x) - 1))
            = (∑ x : Fin N → Bool, D (f x)) - (∑ x : Fin N → Bool, (1 : ℝ)) := by
          rw [Finset.sum_sub_distrib]
        rw [hdiff, hz', hsum1]
        ring
      have hnn : ∀ i : Fin N → Bool, i ∈ (Finset.univ : Finset (Fin N → Bool)) →
          0 ≤ D (f i) - 1 := by
        intro i _
        have := hDge (f i)
        linarith
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (f := fun i => D (f i) - 1)
        (s := (Finset.univ : Finset (Fin N → Bool))) hnn).mp hsub
      intro x
      have hx := hzero x (Finset.mem_univ x)
      have hD1 : D (f x) = 1 := by linarith
      have hDu : Real.sqrt (1 + Real.sqrt (1 - (f x) ^ 2)) = 1 := by
        unfold D at hD1
        exact hD1
      have hA : 0 ≤ 1 + Real.sqrt (1 - (f x) ^ 2) := by
        have := Real.sqrt_nonneg (1 - (f x) ^ 2)
        linarith
      have hz0 : Real.sqrt (1 - (f x) ^ 2) = 0 := by
        have hsq : (Real.sqrt (1 + Real.sqrt (1 - (f x) ^ 2))) ^ 2
            = 1 + Real.sqrt (1 - (f x) ^ 2) := Real.sq_sqrt hA
        rw [hDu] at hsq
        norm_num at hsq
        linarith
      have hz0' : 1 - (f x) ^ 2 ≤ 0 := (Real.sqrt_eq_zero').mp hz0
      have habs1 : (1 : ℝ) ≤ |f x| ^ 2 := by
        rw [sq_abs]
        linarith
      have habs2 : |f x| ^ 2 ≤ 1 := by
        have h := mul_self_le_mul_self (abs_nonneg (f x)) (hbdd x)
        nlinarith [h]
      have hge : 1 ≤ |f x| := by
        nlinarith [abs_nonneg (f x)]
      have hzz : |f x| = 1 := le_antisymm (hbdd x) hge
      by_cases hpos : 0 ≤ f x
      · left
        have h1 : |f x| = f x := abs_of_nonneg hpos
        rw [h1] at hzz
        exact hzz
      · right
        have hneg : f x < 0 := lt_of_not_ge hpos
        have h1 : |f x| = -f x := abs_of_neg hneg
        rw [h1] at hzz
        linarith
    · intro hb
      unfold IsBoolean at hb
      have hall : ∀ x : Fin N → Bool, D (f x) = 1 := by
        intro x
        rcases hb x with h1 | h1
        · rw [h1]
          norm_num [D]
        · rw [h1]
          norm_num [D]
      rw [hdef]
      have heq : (∑ x : Fin N → Bool, D (f x)) = ∑ x : Fin N → Bool, (1 : ℝ) := by
        simp_rw [hall]
      rw [heq, hsum1]
      have hdiv : (2 : ℝ) ^ N / 2 ^ N = 1 := by field_simp
      linarith
