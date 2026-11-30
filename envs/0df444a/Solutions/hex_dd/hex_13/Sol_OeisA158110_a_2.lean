-- Prove2me | solution 1 for OeisA158110.a_2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-27T07:00:30.194761+00:00
-- url     : https://prove2.me/submissions/472e2caa-3c45-43ea-ace6-4d891a31f587

import Mathlib
import Definitions.hex_00.hex_37.Def_OeisA158110_Series
set_option autoImplicit false
open PowerSeries
open Finset
open OeisA158110 (logSeries a)

/-!
Goal: $a(2)=130$, via
$[x^2]\exp(L)=[x^2]L+([x^1]L)^2/2=128+2^2/2=130$.
-/

private lemma const_logSeries : (constantCoeff (logSeries 2 3) : ℚ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [logSeries, coeff_mk]

private lemma coeff_one : coeff 1 (logSeries 2 3) = 2 := by
  simp [logSeries, coeff_mk]

private lemma coeff_two : coeff 2 (logSeries 2 3) = 128 := by
  simp [logSeries, coeff_mk]
  norm_num

private lemma coeff_two_sq :
    coeff 2 ((logSeries 2 3) ^ 2) = (coeff 1 (logSeries 2 3)) ^ 2 := by
  set L := logSeries 2 3
  rw [pow_two, coeff_mul]
  have had :
      (HasAntidiagonal.antidiagonal (2 : ℕ) : Finset (ℕ × ℕ)) =
        {(0, 2), (1, 1), (2, 0)} := by
    decide
  rw [had, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have h0 : coeff 0 L = 0 := by
    simpa [coeff_zero_eq_constantCoeff_apply] using const_logSeries
  simp [h0]
  ring

private lemma coeff_pow_two_of_ge_three (d : ℕ) (hd : 3 ≤ d) :
    coeff 2 ((logSeries 2 3) ^ d) = 0 := by
  set L := logSeries 2 3
  have hord : (1 : ℕ∞) ≤ order L :=
    (one_le_order_iff_constCoeff_eq_zero).2 const_logSeries
  have hpow : (d : ℕ∞) ≤ order (L ^ d) := by
    calc
      (d : ℕ∞) = d • (1 : ℕ∞) := by simp
      _ ≤ d • order L := nsmul_le_nsmul_right hord d
      _ ≤ order (L ^ d) := le_order_pow L d
  have h2d : (2 : ℕ∞) < (d : ℕ∞) :=
    (Nat.cast_lt (α := ℕ∞)).mpr (Nat.lt_of_lt_of_le (by decide : 2 < 3) hd)
  exact coeff_of_lt_order 2 (lt_of_lt_of_le h2d hpow)

private lemma coeff_two_subst :
    coeff 2 (subst (logSeries 2 3) (exp ℚ)) =
      coeff 2 (logSeries 2 3) + (coeff 1 (logSeries 2 3)) ^ 2 / 2 := by
  set L := logSeries 2 3
  have hHas : HasSubst L := HasSubst.of_constantCoeff_zero' const_logSeries
  rw [coeff_subst' hHas (exp ℚ) 2]
  let s : Finset ℕ := {0, 1, 2}
  have hsupp :
      (Function.support fun d : ℕ => coeff d (exp ℚ) • coeff 2 (L ^ d)) ⊆ ↑s := by
    intro d hd
    have hne : coeff d (exp ℚ) • coeff 2 (L ^ d) ≠ 0 := hd
    have hd_le : d ≤ 2 := by
      by_contra hgt
      have hd3 : 3 ≤ d := by omega
      have hz : coeff 2 (L ^ d) = 0 := coeff_pow_two_of_ge_three d hd3
      simp [hz] at hne
    simp [s]
    omega
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  change ∑ d ∈ ({0, 1, 2} : Finset ℕ), coeff d (exp ℚ) • coeff 2 (L ^ d) =
      coeff 2 L + (coeff 1 L) ^ 2 / 2
  rw [sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton]
  have t0 : coeff 0 (exp ℚ) • coeff 2 (L ^ 0) = 0 := by
    simp [pow_zero, PowerSeries.coeff_one]
  have t1 : coeff 1 (exp ℚ) • coeff 2 (L ^ 1) = coeff 2 L := by
    simp [coeff_exp, pow_one, Algebra.algebraMap_self, smul_eq_mul]
  have t2 : coeff 2 (exp ℚ) • coeff 2 (L ^ 2) = (coeff 1 L) ^ 2 / 2 := by
    simp [coeff_exp, Algebra.algebraMap_self, smul_eq_mul, coeff_two_sq, L]
    ring
  rw [t0, t1, t2, zero_add]

theorem solution : a 2 = 130 := by
  unfold a
  rw [coeff_two_subst, coeff_two, coeff_one]
  norm_num
