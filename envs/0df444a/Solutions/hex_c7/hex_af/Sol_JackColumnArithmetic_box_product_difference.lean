-- Prove2me | solution 1 for JackColumnArithmetic.box_product_difference
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T09:56:12.974137+00:00
-- url     : https://prove2.me/submissions/d8628878-dd22-4925-beb2-829993d43a9b

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Arithmetic part of the Chen–Khare–Sahi counterexample.
Source: https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-khare-sahi-jack/PROOF.md

The inputs are the box products in the written argument. Identifying them with
the column coefficients of normalized Jack polynomials is a separate theorem.
-/
set_option autoImplicit false
namespace JackColumn

/-- Factors for the boxes shared by (3,2) and (3,1,1). -/
noncomputable def shared (n a : ℝ) : ℝ :=
  (1/n) * ((1-a)/(n+a)) * ((1-2*a)/(n+2*a)) * (2/(n-1))

noncomputable def shape32 (n a : ℝ) : ℝ := shared n a * ((2-a)/(n-1+a))
noncomputable def shape311 (n a : ℝ) : ℝ := shared n a * (3/(n-2))

noncomputable def closedForm (n a : ℝ) : ℝ :=
  2*(n+1)*(1-a)*(2*a-1)*(1+a) / (n*(n-1)*(n-2)*(n+a)*(n+2*a)*(n-1+a))

theorem factorization (n a : ℝ) (hn : 5 ≤ n) (ha : 0 < a) :
    shape32 n a - shape311 n a = closedForm n a := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hn2 : 0 < n-2 := by linarith
  unfold shape32 shape311
  rw [← mul_sub]
  unfold shared closedForm
  field_simp
  ring

theorem positive (n a : ℝ) (hn : 5 ≤ n) (hl : 1/2 < a) (hu : a < 1) :
    0 < closedForm n a := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hn2 : 0 < n-2 := by linarith
  have ha : 0 < a := by linarith
  have h1 : 0 < 1-a := by linarith
  have h2 : 0 < 2*a-1 := by linarith
  unfold closedForm
  positivity

theorem all_ranks (n : ℕ) (hn : 5 ≤ n) (τ : ℝ) (hl : 1 < τ) (hu : τ < 2) :
    shape32 n (1/τ) - shape311 n (1/τ) = closedForm n (1/τ) ∧
    0 < shape32 n (1/τ) - shape311 n (1/τ) := by
  have ht : 0 < τ := by linarith
  have lo : (1:ℝ)/2 < 1/τ := by
    rw [lt_div_iff₀ ht]
    linarith
  have hi : 1/τ < 1 := by
    rw [div_lt_iff₀ ht]
    linarith
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  have e := factorization n (1/τ) h (by positivity)
  exact ⟨e, e.symm ▸ positive n (1/τ) h lo hi⟩

theorem rank_five : shape32 5 (2/3) - shape311 5 (2/3) = 1/4522 := by
  norm_num [shape32, shape311, shared]

end JackColumn

theorem solution (n : ℕ) (hn : 5 ≤ n) (τ : ℝ) (hl : 1 < τ) (hu : τ < 2) :
    let x : ℝ := n
    let a : ℝ := 1/τ
    let B := (1/x) * ((1-a)/(x+a)) * ((1-2*a)/(x+2*a)) * (2/(x-1))
    let D := B * ((2-a)/(x-1+a)) - B * (3/(x-2))
    D = 2*(x+1)*(1-a)*(2*a-1)*(1+a) / (x*(x-1)*(x-2)*(x+a)*(x+2*a)*(x-1+a)) ∧
      0 < D := by 
  exact JackColumn.all_ranks n hn τ hl hu
