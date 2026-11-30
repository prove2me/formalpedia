-- Prove2me | Theorems.hex_05.hex_94.Thm_OAI_ActualEisensteinCubic_prime_sixth_row_approx_ideal_norm
-- name    : OAI.ActualEisensteinCubic.prime_sixth_row_approx_ideal_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T05:21:55.584113+00:00
-- url     : https://prove2.me/theorems/0594fcb8-8646-4c4c-987f-4893c2e5ddbc
-- title:
--   Actual Eisenstein Cubic: prime sixth row approx ideal norm
-- statement:
--   The Actual Eisenstein Cubic construction uses the prime sixth row approx ideal norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/QuadraticTrace.lean#L71-L92
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/QuadraticTrace.lean#L71-L92

import Definitions.hex_6e.hex_9c.Def_OAI_NumberTheory_DirichletL_Arithmetic_LatticeCount
import Definitions.hex_03.hex_6d.Def_OAI_NumberTheory_DirichletL_GaussSum_QuadraticTrace
set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open OAI.ActualEisensteinCubic

theorem OAI.ActualEisensteinCubic.prime_sixth_row_approx_ideal_norm
    {ι : Type*} (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hgood : ∀ i, lambda ∉ P i)
    (columns : Finset O) (support : O → Finset ι)
    (weight : O → ℂ) (p : O) (hp : p ≠ 0)
    (hprime : (Ideal.span {p} : Ideal O).IsMaximal)
    (D : ℕ)
    (hsupport : ∀ n ∈ columns, ∀ i ∈ support n, n ∈ P i)
    (hcolnorm : ∀ n ∈ columns,
      Ideal.absNorm (Ideal.span {n}) ≤ D)
    (hweight : ∀ n ∈ columns, ‖weight n‖ ≤ 1) :
    ‖(∑ n ∈ columns, weight n) -
      (∑ n ∈ columns,
        weight n * finiteSquarefreeRow P hgood (support n) (p ^ 6))‖ ≤
      (64 * (D / Ideal.absNorm (Ideal.span {p}) + 1) : ℕ) := by sorry
