-- Prove2me | Theorems.hex_0e.hex_75.Thm_DirichletTransform_carlsonGeneratingCoeff_cons_antidiag
-- name    : DirichletTransform.carlsonGeneratingCoeff_cons_antidiag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:31:27.291053+00:00
-- url     : https://prove2.me/theorems/0e7565bd-145b-5992-b1a4-697dbb781883
-- title:
--   Dirichlet Transform: carlson Generating Coeff cons antidiag
-- statement:
--   One antidiagonal slice of the Cauchy product for a `cons` generating coefficient.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L47-L137
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L47-L137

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

theorem DirichletTransform.carlsonGeneratingCoeff_cons_antidiag {s : Finset ι} {i : ι} (hi : i ∉ s)
    (b z : ι → ℂ) (t : ℂ) {k l n : ℕ} (hkl : k + l = n) :
    ∑ m ∈ piAntidiag s l,
        (Nat.multinomial (cons i s hi) (m + fun j => if j = i then k else 0) : ℂ) *
          (∏ j ∈ cons i s hi, z j ^ (m j + if j = i then k else 0)) *
          (∏ j ∈ cons i s hi,
            (ascPochhammer ℂ (m j + if j = i then k else 0)).eval (b j)) /
        (n.factorial : ℂ) * t ^ n =
      ((ascPochhammer ℂ k).eval (b i) / (k.factorial : ℂ) * (t * z i) ^ k) *
        (carlsonGeneratingCoeff s b z l / (l.factorial : ℂ) * t ^ l) := by sorry
