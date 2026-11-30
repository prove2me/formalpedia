-- Prove2me | Theorems.hex_2f.hex_ce.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_integralCoefficient_eq_of_initial_and_bars_eq
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.integralCoefficient_eq_of_initial_and_bars_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:42:46.096908+00:00
-- url     : https://prove2.me/theorems/2fcece97-b211-50fb-99ea-46cfc98c68b9
-- title:
--   Top Flag Subdivision: integral Coefficient eq of initial and bars eq
-- statement:
--   A maximal flag's coefficient only depends on its bottom cell and its sequence of bar sets.
--   In particular, changing only the final top cell does not change the coefficient.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L134-L146
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L134-L146

import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.integralCoefficient_eq_of_initial_and_bars_eq
    (s t : Simplex p (p - 1))
    (hzero : s 0 = t 0)
    (hbars : ∀ i : Fin (p - 1 + 1), (s i).bars = (t i).bars) :
    integralCoefficient s = integralCoefficient t := by sorry
