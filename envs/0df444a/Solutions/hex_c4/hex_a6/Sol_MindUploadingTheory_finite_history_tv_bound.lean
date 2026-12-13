-- Prove2me | solution 1 for MindUploadingTheory.finite_history_tv_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T06:07:36.065932+00:00
-- url     : https://prove2.me/submissions/25fda5f1-90c9-4678-a1b6-4223c73789ba

import Definitions.hex_3e.hex_b9.Def_MUT_HistoryLaws
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MindUploadingTheory
open scoped BigOperators

private theorem sum_snoc {X : Type} [Fintype X] {T : ℕ} (f : (Fin (T+1) → X) → ℝ) :
    (∑ s, f s) = ∑ p : Fin T → X, ∑ x : X, f (Fin.snoc p x) := by
  classical
  calc
    _ = ∑ v : X × (Fin T → X), f (Fin.snoc v.2 v.1) :=
      (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (T+1) => X))
        (fun v => f (Fin.snoc v.2 v.1)) f (fun _ => rfl)).symm
    _ = ∑ x : X, ∑ p : Fin T → X, f (Fin.snoc p x) := Fintype.sum_prod_type _
    _ = _ := Finset.sum_comm

private theorem ofFn_snoc {X : Type} {T : ℕ} (p : Fin T → X) (x : X) :
    List.ofFn (Fin.snoc p x) = List.ofFn p ++ [x] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem history_snoc {X : Type} (μ : X → ℝ) (P : List X → X → ℝ)
    (T : ℕ) (p : Fin (T+1) → X) (x : X) :
    finiteHistoryPath μ P (T+1) (Fin.snoc p x) =
      finiteHistoryPath μ P T p * P (List.ofFn p) x := by
  unfold finiteHistoryPath
  rw [Fin.prod_univ_castSucc, Fin.snoc_apply_zero, mul_assoc]
  have hlast : (Fin.last T).succ = Fin.last (T+1) := by ext; rfl
  have ht : (List.ofFn (Fin.snoc p x)).take ((Fin.last T).val + 1) = List.ofFn p := by
    rw [ofFn_snoc, List.take_append_of_le_length (by simp)]
    simp
  have he (t : Fin T) : (List.ofFn (Fin.snoc p x)).take (t.castSucc.val + 1) =
      (List.ofFn p).take (t.val + 1) := by
    rw [ofFn_snoc, List.take_append_of_le_length (by simp only [List.length_ofFn]; omega)]
    rfl
  rw [ht, hlast, Fin.snoc_last]
  congr 2
  apply Finset.prod_congr rfl
  intro t _
  simp only [he, ← Fin.castSucc_succ, Fin.snoc_castSucc]

private theorem history_law {X : Type} [Fintype X] (μ : X → ℝ)
    (P : List X → X → ℝ) (hμ : IsFiniteLaw μ) (hP : ∀ s, IsFiniteLaw (P s)) (T : ℕ) :
    IsFiniteLaw (finiteHistoryPath μ P T) := by
  constructor
  · intro s
    unfold finiteHistoryPath
    exact mul_nonneg (hμ.1 _) (Finset.prod_nonneg fun t _ => (hP _).1 _)
  · induction T with
    | zero =>
      rw [sum_snoc]
      have h0 (s : Fin 0 → X) (x : X) : Fin.snoc (α := fun _ => X) s x (0 : Fin 1) = x :=
        by rw [Fin.snoc_zero]
      simp [finiteHistoryPath, h0, hμ.2]
    | succ T ih =>
      rw [sum_snoc]
      simp_rw [history_snoc, ← Finset.mul_sum, fun p : Fin (T+1) → X => (hP (List.ofFn p)).2, mul_one]
      exact ih

private theorem tv_overlap {X : Type} [Fintype X] (p q : X → ℝ)
    (hp : IsFiniteLaw p) (hq : IsFiniteLaw q) :
    finiteTV p q = 1 - ∑ x, min (p x) (q x) := by
  have hab (x : X) : |p x - q x| = p x + q x - 2 * min (p x) (q x) := by
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  unfold finiteTV
  simp_rw [hab, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hp.2, hq.2]
  ring

private theorem history_overlap {X : Type} [Fintype X] (μ ν : X → ℝ)
    (P Q : List X → X → ℝ) (hμ : IsFiniteLaw μ) (hν : IsFiniteLaw ν)
    (hP : ∀ h, IsFiniteLaw (P h)) (hQ : ∀ h, IsFiniteLaw (Q h))
    (δ₀ δ : ℝ) (hδ : δ ≤ 1) (hbase : finiteTV μ ν ≤ δ₀)
    (hstep : ∀ h, finiteTV (P h) (Q h) ≤ δ) (T : ℕ) :
    (1-δ₀)*(1-δ)^T ≤ ∑ p, min (finiteHistoryPath μ P T p) (finiteHistoryPath ν Q T p) := by
  classical
  have hlocal (h : List X) : 1 - δ ≤ ∑ x, min (P h x) (Q h x) := by
    have he := hstep h
    rw [tv_overlap _ _ (hP h) (hQ h)] at he
    linarith
  induction T with
  | zero =>
    rw [pow_zero, mul_one, sum_snoc]
    have hh (s : Fin 0 → X) (x : X) : Fin.snoc (α := fun _ => X) s x (0 : Fin 1) = x :=
        by rw [Fin.snoc_zero]
    simp only [finiteHistoryPath, hh, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fintype.sum_unique]
    rw [tv_overlap μ ν hμ hν] at hbase
    linarith
  | succ T ih =>
    let m (s : Fin (T+1) → X) := min (finiteHistoryPath μ P T s) (finiteHistoryPath ν Q T s)
    have hm (s) : 0 ≤ m s :=
      le_min ((history_law μ P hμ hP T).1 s) ((history_law ν Q hν hQ T).1 s)
    calc
      _ = ((1-δ₀)*(1-δ)^T)*(1-δ) := by rw [pow_succ, mul_assoc]
      _ ≤ (∑ s, m s)*(1-δ) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ)
      _ = ∑ s, m s*(1-δ) := Finset.sum_mul ..
      _ ≤ ∑ s, m s*(∑ x, min (P (List.ofFn s) x) (Q (List.ofFn s) x)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hlocal (List.ofFn s)) (hm s)
      _ = ∑ s : Fin (T+1) → X, ∑ x, m s * min (P (List.ofFn s) x) (Q (List.ofFn s) x) := by
        simp_rw [Finset.mul_sum]
      _ ≤ _ := by
        rw [sum_snoc (T := T+1)]
        simp_rw [history_snoc]
        apply Finset.sum_le_sum
        intro s _
        apply Finset.sum_le_sum
        intro x _
        apply le_min
        · exact mul_le_mul (min_le_left _ _) (min_le_left _ _)
            (le_min ((hP _).1 _) ((hQ _).1 _)) ((history_law μ P hμ hP T).1 _)
        · exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
            (le_min ((hP _).1 _) ((hQ _).1 _)) ((history_law ν Q hν hQ T).1 _)

private theorem push_tv {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (o : X → Y) (p q : X → ℝ) :
    finiteTV (fun y => ∑ x, if o x = y then p x else 0)
      (fun y => ∑ x, if o x = y then q x else 0) ≤ finiteTV p q := by
  unfold finiteTV
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hd (y : Y) :
      (∑ x, if o x = y then p x else 0) - (∑ x, if o x = y then q x else 0) =
      ∑ x, if o x = y then p x - q x else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : o x = y <;> simp [h]
  simp_rw [hd]
  calc
    _ ≤ ∑ y, ∑ x, |if o x = y then p x - q x else 0| :=
      Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |p x - q x| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (o x)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp

private theorem product_error_linear (δ₀ δ : ℝ) (hδ₀ : 0 ≤ δ₀ ∧ δ₀ ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (T : ℕ) :
    1 - (1 - δ₀) * (1 - δ)^T ≤ δ₀ + T * δ := by
  have hPow (T : ℕ) : (1 - δ)^T ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hδ.2) (by linarith [hδ.1])
  induction T with
  | zero => simp
  | succ T ih =>
    have he : (1-δ₀)*(1-δ)^T ≤ 1 := by
      calc
        _ ≤ (1-δ₀)*1 := mul_le_mul_of_nonneg_left (hPow T) (sub_nonneg.mpr hδ₀.2)
        _ ≤ 1 := by linarith [hδ₀.1]
    have hm := mul_le_mul_of_nonneg_right he hδ.1
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [ih, hm]

theorem solution
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ ν : X → ℝ) (P Q : List X → X → ℝ) (o : X → Y)
    (δ₀ δ : ℝ) (T : ℕ)
    (hμ : IsFiniteLaw μ) (hν : IsFiniteLaw ν)
    (hP : ∀ h, IsFiniteLaw (P h)) (hQ : ∀ h, IsFiniteLaw (Q h))
    (hδ₀ : 0 ≤ δ₀ ∧ δ₀ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hinit : finiteTV μ ν ≤ δ₀)
    (hlocal : ∀ h, finiteTV (P h) (Q h) ≤ δ) :
    finiteTV (finiteObservedPath μ P o T) (finiteObservedPath ν Q o T)
      ≤ 1 - (1 - δ₀) * (1 - δ) ^ T ∧
    1 - (1 - δ₀) * (1 - δ) ^ T ≤ δ₀ + T * δ := by
  refine ⟨?_, product_error_linear δ₀ δ hδ₀ hδ T⟩
  have hh := history_overlap μ ν P Q hμ hν hP hQ δ₀ δ hδ.2 hinit hlocal T
  calc
    _ ≤ finiteTV (finiteHistoryPath μ P T) (finiteHistoryPath ν Q T) :=
      push_tv (fun s i => o (s i)) _ _
    _ = 1 - ∑ s, min (finiteHistoryPath μ P T s) (finiteHistoryPath ν Q T s) :=
      tv_overlap _ _ (history_law μ P hμ hP T) (history_law ν Q hν hQ T)
    _ ≤ _ := sub_le_sub_left hh 1
