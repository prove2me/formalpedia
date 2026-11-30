-- Prove2me | Theorems.hex_3e.hex_a8.Thm_NRR_FiniteGenericPerturbation_eval_matrixPath
-- name    : NRR.FiniteGenericPerturbation.eval_matrixPath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:59:20.198888+00:00
-- url     : https://prove2.me/theorems/3ea8b716-9bca-4e8b-9798-5c68187f05db
-- title:
--   Finite Generic Perturbation: eval matrix Path
-- statement:
--   Evaluation of the polynomial matrix path.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L29-L33
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L29-L33

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]

theorem NRR.FiniteGenericPerturbation.eval_matrixPath (A B : Matrix n n Real) (t : Real) :
    (evalRingHom t).mapMatrix (matrixPath A B) = (1 - t) • A + t • B := by sorry
