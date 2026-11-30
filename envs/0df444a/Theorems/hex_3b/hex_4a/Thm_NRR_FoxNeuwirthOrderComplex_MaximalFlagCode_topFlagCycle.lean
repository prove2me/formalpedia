-- Prove2me | Theorems.hex_3b.hex_4a.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_topFlagCycle
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.topFlagCycle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:58:18.174027+00:00
-- url     : https://prove2.me/theorems/3b4a75e4-2a49-53a3-b7a4-b9fe415e90c7
-- title:
--   Maximal Flag Code: top Flag Cycle
-- statement:
--   The top-flag subdivision is an unconditional mod-`p` simplicial cycle.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagEncodingStepTwo.lean#L102-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagEncodingStepTwo.lean#L102-L104

import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_4e.hex_dd.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepTwo
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
open TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.topFlagCycle :
    ∀ {p : Nat} (hp : Nat.Prime p), TopFlagSubdivision.boundary hp = 0 := by sorry
