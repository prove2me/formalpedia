-- Prove2me | Theorems.hex_0e.hex_8e.Thm_DirichletTransform_TwoVariable_carlsonAffinePolynomial_pair
-- name    : DirichletTransform.TwoVariable.carlsonAffinePolynomial_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:33:23.876381+00:00
-- url     : https://prove2.me/theorems/0e8ed6ed-9407-5278-8ea3-7a71e57b41a2
-- title:
--   Two Variable: carlson Affine Polynomial pair
-- statement:
--   The affine polynomial for a pair is the expected two-term linear polynomial.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L27-L30
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L27-L30

module
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.carlsonAffinePolynomial_pair (x y : ℂ) :
    carlsonAffinePolynomial (pair x y) =
      MvPolynomial.C x * MvPolynomial.X 0 + MvPolynomial.C y * MvPolynomial.X 1 := by sorry
