-- Prove2me | Theorems.hex_10.hex_86.Thm_UpperTheory_Gal_W2_archEx_of
-- name    : UpperTheory.Gal.W2.archEx_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:19:11.339899+00:00
-- url     : https://prove2.me/theorems/1086df2d-c130-5a26-afe3-5fd5544c3707
-- title:
--   W2: arch Ex of
-- statement:
--   The W2 construction uses the arch Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PArchEx.lean#L13-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PArchEx.lean#L13-L87

import Definitions.hex_32.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LineBasis
import Definitions.hex_5b.hex_74.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsHermitianDiagonalizationAtInfinitePlaceOfS
import Definitions.hex_76.hex_f1.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_SpanRealMatrixMulVecInfinitePlaceEmbeddingEqTop
import Definitions.hex_f3.hex_17.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_TraceConjDotProductEqSumInfinitePlaces
import Definitions.hex_c0.hex_d7.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ReMulSignatureIPosOfHermitianTraceFormula
import Definitions.hex_4d.hex_e8.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_FinrankArchimedeanEqTwoMulDim
import Definitions.hex_0d.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PArchEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.W2

theorem UpperTheory.Gal.W2.archEx_of :
    UpperTheory.Gal.W2.FMat → UpperTheory.Gal.W2.FForm → UpperTheory.Gal.W2.SN → UpperTheory.Gal.W2.ArchSpan → UpperTheory.Gal.W2.ArchEx := by sorry
