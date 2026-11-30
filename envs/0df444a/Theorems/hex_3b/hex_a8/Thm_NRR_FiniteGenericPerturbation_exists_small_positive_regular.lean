-- Prove2me | Theorems.hex_3b.hex_a8.Thm_NRR_FiniteGenericPerturbation_exists_small_positive_regular
-- name    : NRR.FiniteGenericPerturbation.exists_small_positive_regular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:33.185006+00:00
-- url     : https://prove2.me/theorems/3ba8988a-d9ca-54be-8ef1-45a84ca9d0b7
-- title:
--   Finite Generic Perturbation: exists small positive regular
-- statement:
--   Simultaneous regularization of a finite family of matrix paths.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L89-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L89-L101

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]

theorem NRR.FiniteGenericPerturbation.exists_small_positive_regular
    [Fintype I]
    (A B : I → Matrix n n Real)
    (hB : ∀ i, Matrix.det (B i) ≠ 0)
    {eps : Real} (heps : 0 < eps) :
    ∃ t : Real, 0 < t ∧ t < eps ∧
      ∀ i, Matrix.det ((1 - t) • A i + t • B i) ≠ 0 := by sorry
