-- Prove2me | solution 1 for MindUploadingTheory.functional_information_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:04:29.324249+00:00
-- url     : https://prove2.me/submissions/448e6612-81cb-4a78-aa17-c8257eac5cb5

import Definitions.hex_a9.hex_91.Def_MUT_FunctionalInformation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MindUploadingTheory
open scoped BigOperators

private theorem finite_kl_nonnegative {Z : Type} [Fintype Z]
    (P Q : Z → ℝ) (hp : ∀ z, 0 ≤ P z) (hq : ∀ z, 0 ≤ Q z)
    (hp1 : ∑ z, P z = 1) (hq1 : ∑ z, Q z = 1)
    (habs : ∀ z, 0 < P z → 0 < Q z) :
    0 ≤ ∑ z, P z * Real.log (P z / Q z) := by
  have h (z : Z) : P z - Q z ≤ P z * Real.log (P z / Q z) := by
    rcases eq_or_lt_of_le (hp z) with he | hpos
    · rw [← he, zero_mul, zero_sub]
      exact neg_nonpos.mpr (hq z)
    · have hqpos := habs z hpos
      have ht := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hqpos hpos)) hpos.le
      have hcancel : P z * (Q z / P z) = Q z := by
        rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
      rw [mul_sub, mul_one, hcancel,
        Real.log_div hqpos.ne' hpos.ne'] at ht
      rw [Real.log_div hpos.ne' hqpos.ne']
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)
  rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at hsum
  exact hsum

theorem solution
    {X Z C : Type} [Fintype X] [Fintype Z] [Fintype C] [DecidableEq C]
    (p : X → ℝ) (E : X → Z → ℝ) (task : X → C) (D : Z → C)
    (hp : IsFiniteLaw p) (hE : ∀ x, IsFiniteLaw (E x))
    (hcorrect : ∀ x z, 0 < p x → 0 < E x z → D z = task x) :
    finiteEntropy (fun c => ∑ x, if task x = c then p x else 0) ≤
      finiteMutualInformation p E := by
  classical
  let q := finiteChannelOutput p E
  let r (c : C) := ∑ x, if task x = c then p x else 0
  have hq0 (z : Z) : 0 ≤ q z :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) ((hE x).1 z)
  have hqpos {x z} (hx : 0 < p x) (he : 0 < E x z) : 0 < q z :=
    (mul_pos hx he).trans_le (Finset.single_le_sum
      (s := Finset.univ) (f := fun y => p y * E y z)
      (fun y _ => mul_nonneg (hp.1 y) ((hE y).1 z)) (Finset.mem_univ x))
  have hrpos {x} (hx : 0 < p x) : 0 < r (task x) := by
    have hh : (if task x = task x then p x else 0) ≤ r (task x) :=
      Finset.single_le_sum (s := Finset.univ) (f := fun y => if task y = task x then p y else 0)
        (fun y _ => by split <;> simp [hp.1 y]) (Finset.mem_univ x)
    exact hx.trans_le (by simpa using hh)
  have hzj {x z} (hd : D z ≠ task x) : p x * E x z = 0 := by
    rcases eq_or_lt_of_le (hp.1 x) with hx | hx
    · simp [← hx]
    rcases eq_or_lt_of_le ((hE x).1 z) with he | he
    · simp [← he]
    · exact (hd (hcorrect x z hx he)).elim
  have hrq (c : C) : (∑ z, if D z = c then q z else 0) = r c := by
    calc
      _ = ∑ z, ∑ x, if D z = c then p x * E x z else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hh : D z = c <;> simp [hh, q, finiteChannelOutput]
      _ = ∑ x, ∑ z, if D z = c then p x * E x z else 0 := Finset.sum_comm
      _ = ∑ x, ∑ z, if task x = c then p x * E x z else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro z _
        by_cases h₁ : D z = c <;> by_cases h₂ : task x = c
        · simp [h₁, h₂]
        · have hne : D z ≠ task x := fun e => h₂ (e.symm.trans h₁)
          simp [h₁, h₂, hzj hne]
        · have hne : D z ≠ task x := fun e => h₁ (e.trans h₂)
          simp [h₁, h₂, hzj hne]
        · simp [h₁, h₂]
      _ = r c := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : task x = c
        · simp only [if_pos hx, ← Finset.mul_sum, (hE x).2, mul_one]
        · simp [hx]
  have hrow (x : X) (hx : 0 < p x) :
      - Real.log (r (task x)) ≤ ∑ z, E x z * Real.log (E x z / q z) := by
    let a := task x
    have ha : 0 < r a := hrpos hx
    let Q (z : Z) := if D z = a then q z / r a else 0
    have hQ0 (z : Z) : 0 ≤ Q z := by
      by_cases h : D z = a <;> simp [Q, h, div_nonneg (hq0 z) ha.le]
    have hQ1 : ∑ z, Q z = 1 := by
      calc
        _ = ∑ z, (if D z = a then q z else 0) * (r a)⁻¹ := by
          apply Finset.sum_congr rfl
          intro z _
          by_cases h : D z = a <;> simp [Q, h, div_eq_mul_inv]
        _ = 1 := by rw [← Finset.sum_mul, hrq a, ← div_eq_mul_inv, div_self ha.ne']
    have hQpos (z : Z) (hz : 0 < E x z) : 0 < Q z := by
      have hh : D z = a := hcorrect x z hx hz
      simpa [Q, hh] using div_pos (hqpos hx hz) ha
    have hkl := finite_kl_nonnegative (E x) Q (hE x).1 hQ0 (hE x).2 hQ1 hQpos
    have hsplit (z : Z) :
        E x z * Real.log (E x z / q z) =
          E x z * Real.log (E x z / Q z) - E x z * Real.log (r a) := by
      rcases eq_or_lt_of_le ((hE x).1 z) with h0 | he
      · simp [← h0]
      · have hd : D z = a := hcorrect x z hx he
        have hQr : Q z = q z / r a := if_pos hd
        rw [Real.log_div he.ne' (hqpos hx he).ne',
          Real.log_div he.ne' (hQpos z he).ne', hQr, Real.log_div (hqpos hx he).ne' ha.ne']
        ring
    change -Real.log (r a) ≤ _
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (hE x).2, one_mul]
    linarith
  have hmi : finiteMutualInformation p E =
      ∑ x, p x * (∑ z, E x z * Real.log (E x z / q z)) := by
    unfold finiteMutualInformation
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    change p x * E x z * Real.log (E x z / q z) =
      p x * (E x z * Real.log (E x z / q z))
    ring
  have hent : (∑ x, p x * (- Real.log (r (task x)))) =
      finiteEntropy (fun c => ∑ x, if task x = c then p x else 0) := by
    change (∑ x, p x * (- Real.log (r (task x)))) = -(∑ c, r c * Real.log (r c))
    calc
      _ = ∑ x, ∑ c, if task x = c then p x * (- Real.log (r c)) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_eq_single (task x)]
        · simp
        · intro c _ hc
          simp [Ne.symm hc]
        · simp
      _ = ∑ c, ∑ x, if task x = c then p x * (- Real.log (r c)) else 0 := Finset.sum_comm
      _ = ∑ c, r c * (- Real.log (r c)) := by
        apply Finset.sum_congr rfl
        intro c _
        change (∑ x, if task x = c then p x * (- Real.log (r c)) else 0) =
          (∑ x, if task x = c then p x else 0) * (- Real.log (r c))
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        by_cases he : task x = c <;> simp [he]
      _ = _ := by simp [← Finset.sum_neg_distrib]
  rw [← hent, hmi]
  apply Finset.sum_le_sum
  intro x _
  rcases eq_or_lt_of_le (hp.1 x) with he | hx
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (hrow x hx) hx.le
