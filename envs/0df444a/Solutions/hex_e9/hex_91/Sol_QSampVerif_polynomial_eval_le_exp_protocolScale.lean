-- Prove2me | solution 1 for QSampVerif.polynomial_eval_le_exp_protocolScale
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-16T15:51:44.889481+00:00
-- url     : https://prove2.me/submissions/65056672-729d-41d2-bf56-d9ce6d296374

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
import Definitions.hex_cd.hex_0f.Def_CVQC_ProtocolScale
import Theorems.hex_77.hex_da.Thm_QSampVerif_protocolScale_exp_bound

set_option autoImplicit false

open QSampVerif

theorem solution (q : Polynomial ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ lam g : ℕ, ((q.eval (lam + g : ℕ) : ℕ) : ℝ) ≤
      Real.exp (B * protocolScale lam g) := by
  let S : ℕ := ∑ i ∈ q.support, q.coeff i
  refine ⟨(S : ℝ) + q.natDegree, by positivity, ?_⟩
  intro lam g
  let μ := protocolScale lam g
  have hMu : (1 : ℝ) ≤ μ := by exact_mod_cast (by simp [μ, protocolScale] : 1 ≤ μ)
  have hSize : (lam + g : ℝ) ≤ Real.exp μ := by
    linarith [protocolScale_exp_bound lam g]
  have hTerm (i : ℕ) (hi : i ∈ q.support) :
      (lam + g : ℝ) ^ i ≤ Real.exp ((q.natDegree : ℝ) * μ) := by
    have hDegree := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
    calc
      _ ≤ (Real.exp (μ : ℝ)) ^ i := pow_le_pow_left₀ (by positivity) hSize i
      _ = Real.exp ((i : ℝ) * μ) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hDegree) (by positivity))
  have hS : (S : ℝ) ≤ Real.exp (S * (μ : ℝ)) := by
    have hE := Real.add_one_le_exp ((S : ℝ) * μ)
    have hSMu := mul_le_mul_of_nonneg_left hMu (Nat.cast_nonneg (α := ℝ) S)
    linarith
  rw [Polynomial.eval_eq_sum]
  simp only [Polynomial.sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
  change (∑ i ∈ q.support, (q.coeff i : ℝ) * (lam + g : ℝ) ^ i) ≤ _
  calc
    _ ≤ ∑ i ∈ q.support, (q.coeff i : ℝ) * Real.exp ((q.natDegree : ℝ) * μ) := by
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hTerm i hi) (by positivity)
    _ = (S : ℝ) * Real.exp ((q.natDegree : ℝ) * μ) := by
      rw [← Finset.sum_mul]
      simp [S]
    _ ≤ Real.exp ((S : ℝ) * μ) * Real.exp ((q.natDegree : ℝ) * μ) :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    _ = _ := by rw [← Real.exp_add, add_mul]
