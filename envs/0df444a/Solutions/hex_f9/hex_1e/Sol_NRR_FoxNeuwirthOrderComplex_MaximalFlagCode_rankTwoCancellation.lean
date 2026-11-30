-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.rankTwoCancellation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:59:15.118899+00:00
-- url     : https://prove2.me/submissions/7c37d7d6-4496-411a-9ff4-9a4a4ddcb783

import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_4e.hex_dd.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepTwo
import Theorems.hex_10.hex_f7.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_rankTwoCancellation_of_completeEncoding


set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
open TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution : TopFlagSubdivision.RankTwoCancellationTheorem :=
  rankTwoCancellation_of_completeEncoding completeEncoding
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
