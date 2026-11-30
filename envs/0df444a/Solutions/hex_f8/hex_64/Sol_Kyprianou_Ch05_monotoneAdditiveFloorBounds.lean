-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneAdditiveFloorBounds
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T17:36:07.547279+00:00
-- url     : https://prove2.me/submissions/7bcdb2c5-75d2-48d0-b9c0-7c912adba230

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.ENNReal.Real

open Set
open scoped NNReal
open scoped ENNReal

set_option autoImplicit false

theorem solution (f : NNReal → Real) (hadd : ∀ s t, f (s+t) = f s + f t)
    (hm : Monotone f) (t : NNReal) (n : Nat) :
      (n : Real) * (f t - (t : Real) * f 1) ≤ f 1 ∧
      (n : Real) * ((t : Real) * f 1 - f t) ≤ f 1 := by
  have hf0 : f 0 = 0 := by
    have h00 : f 0 = f 0 + f 0 := by
      simpa using hadd (0 : NNReal) (0 : NNReal)
    linarith
  have hf1_nonneg : 0 ≤ f 1 := by
    have h01 : (0 : NNReal) ≤ 1 := by norm_num
    simpa [hf0] using hm h01
  by_cases hn : n = 0
  · subst n
    constructor <;> simpa using hf1_nonneg
  · let k : Nat := Nat.floor ((n : Real) * (t : Real))
    have hf_nat : ∀ d : Nat, f (d : NNReal) = (d : Real) * f 1 := by
      intro d
      induction d with
      | zero =>
          simp [hf0]
      | succ d ih =>
          calc
            f (d.succ : NNReal) = f ((d : NNReal) + 1) := by
              rw [Nat.cast_succ]
            _ = f (d : NNReal) + f 1 := by
              simpa using hadd (d : NNReal) 1
            _ = (d : Real) * f 1 + f 1 := by
              rw [ih]
            _ = (d.succ : Real) * f 1 := by
              rw [Nat.cast_succ]
              ring
    have hft_nat : ∀ d : Nat, f ((d : NNReal) * t) = (d : Real) * f t := by
      intro d
      induction d with
      | zero =>
          simp [hf0]
      | succ d ih =>
          calc
            f ((d.succ : NNReal) * t) = f ((d : NNReal) * t + t) := by
              rw [Nat.cast_succ, add_mul, one_mul]
            _ = f ((d : NNReal) * t) + f t := by
              simpa using hadd ((d : NNReal) * t) t
            _ = (d : Real) * f t + f t := by
              rw [ih]
            _ = (d.succ : Real) * f t := by
              rw [Nat.cast_succ]
              ring
    have hk_le_real : (k : Real) ≤ (n : Real) * (t : Real) := by
      dsimp [k]
      exact Nat.floor_le (by positivity)
    have hk_lt_real : (n : Real) * (t : Real) < (k : Real) + 1 := by
      dsimp [k]
      exact Nat.lt_floor_add_one ((n : Real) * (t : Real))
    have hk_le_nn : (k : NNReal) ≤ (n : NNReal) * t := by
      rw [← NNReal.coe_le_coe]
      simpa using hk_le_real
    have hk_lt_nn : (n : NNReal) * t < ((k + 1 : Nat) : NNReal) := by
      rw [← NNReal.coe_lt_coe]
      simpa [Nat.cast_add, Nat.cast_one] using hk_lt_real
    have h_low_bound : (k : Real) * f 1 ≤ (n : Real) * f t := by
      calc
        (k : Real) * f 1 = f (k : NNReal) := by
          rw [hf_nat k]
        _ ≤ f ((n : NNReal) * t) := hm hk_le_nn
        _ = (n : Real) * f t := by
          rw [hft_nat n]
    have h_up_mono : f ((n : NNReal) * t) ≤ f (((k + 1 : Nat) : NNReal)) := hm (le_of_lt hk_lt_nn)
    have h_up_bound : (n : Real) * f t ≤ ((k + 1 : Nat) : Real) * f 1 := by
      calc
        (n : Real) * f t = f ((n : NNReal) * t) := by
          rw [hft_nat n]
        _ ≤ f (((k + 1 : Nat) : NNReal)) := h_up_mono
        _ = ((k + 1 : Nat) : Real) * f 1 := hf_nat (k + 1)
    have h_up_bound' : (n : Real) * f t ≤ ((k : Real) + 1) * f 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using h_up_bound
    have hk_le_f1 : (k : Real) * f 1 ≤ (n : Real) * (t : Real) * f 1 := by
      exact mul_le_mul_of_nonneg_right hk_le_real hf1_nonneg
    have hk_lt_f1 : (n : Real) * (t : Real) * f 1 ≤ ((k : Real) + 1) * f 1 := by
      exact mul_le_mul_of_nonneg_right (le_of_lt hk_lt_real) hf1_nonneg
    constructor
    · nlinarith [h_up_bound', hk_le_f1]
    · nlinarith [h_low_bound, hk_lt_f1]
