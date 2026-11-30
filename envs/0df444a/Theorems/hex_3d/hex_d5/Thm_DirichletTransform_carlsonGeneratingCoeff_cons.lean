-- Prove2me | Theorems.hex_3d.hex_d5.Thm_DirichletTransform_carlsonGeneratingCoeff_cons
-- name    : DirichletTransform.carlsonGeneratingCoeff_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:32:07.454445+00:00
-- url     : https://prove2.me/theorems/3dd5c431-5719-5e4f-b47c-c964f5797a7a
-- title:
--   Dirichlet Transform: carlson Generating Coeff cons
-- statement:
--   Adjoining one Carlson coordinate corresponds to the Cauchy product of generating
--   series.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L141-L168
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L141-L168

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
set_option autoImplicit true
@[expose] public section
open Complex Filter Finset
open scoped Classical Topology Nat
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonGeneratingCoeff_cons {s : Finset ι} {i : ι} (hi : i ∉ s)
    (b z : ι → ℂ) (t : ℂ) (n : ℕ) :
    carlsonGeneratingCoeff (cons i s hi) b z n / (n.factorial : ℂ) * t ^ n =
      ∑ k ∈ range (n + 1),
        ((ascPochhammer ℂ k).eval (b i) / (k.factorial : ℂ) * (t * z i) ^ k) *
          (carlsonGeneratingCoeff s b z (n - k) / ((n - k).factorial : ℂ) *
            t ^ (n - k)) := by sorry
