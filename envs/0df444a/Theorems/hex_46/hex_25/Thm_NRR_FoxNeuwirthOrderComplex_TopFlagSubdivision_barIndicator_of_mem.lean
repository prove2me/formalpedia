-- Prove2me | Theorems.hex_46.hex_25.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_barIndicator_of_mem
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.barIndicator_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:42:18.164035+00:00
-- url     : https://prove2.me/theorems/4625a7d7-c2bf-5980-b29f-856245510819
-- title:
--   Top Flag Subdivision: bar Indicator of mem
-- statement:
--   The Top Flag Subdivision construction uses the bar Indicator of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L38-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L38-L41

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

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.barIndicator_of_mem
    (c : BarredPermutation p) (r : Fin (p - 1)) (hr : r ∈ c.bars) :
    barIndicator c r = 1 := by sorry
