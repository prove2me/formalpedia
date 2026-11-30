-- Prove2me | Theorems.hex_34.hex_3e.Thm_NRR_FiniteGenericPerturbation_eval_one_determinantPath
-- name    : NRR.FiniteGenericPerturbation.eval_one_determinantPath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:30:37.902195+00:00
-- url     : https://prove2.me/theorems/343e1bad-0f4a-410d-8629-4b9b0d3c2e1e
-- title:
--   Finite Generic Perturbation: eval one determinant Path
-- statement:
--   At parameter one the determinant polynomial evaluates to the target determinant.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L45-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L45-L48

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]

theorem NRR.FiniteGenericPerturbation.eval_one_determinantPath (A B : Matrix n n Real) :
    eval 1 (determinantPath A B) = Matrix.det B := by sorry
