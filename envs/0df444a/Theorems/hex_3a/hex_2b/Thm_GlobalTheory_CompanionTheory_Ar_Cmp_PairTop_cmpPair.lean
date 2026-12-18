-- Prove2me | Theorems.hex_3a.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PairTop_cmpPair
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.PairTop.cmpPair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:44:19.158014+00:00
-- url     : https://prove2.me/theorems/3a2b3449-a829-5a91-b401-89d6b7ae6edb
-- title:
--   Pair Top: cmp Pair
-- statement:
--   The Pair Top construction uses the cmp Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmpPairOfInputs.lean#L79-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmpPairOfInputs.lean#L79-L142

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeTieCompareStatement
import Definitions.hex_09.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelComparisonLimitStatement
import Definitions.hex_2b.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RootFundamentalWeightDualityStatement
import Definitions.hex_68.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationFibreProductCompatibleStatement
import Definitions.hex_6f.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsoLineOnEquivalenceStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_f2.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmpPairOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PairTop

theorem GlobalTheory.CompanionTheory.Ar.Cmp.PairTop.cmpPair : PB.Inputs → CmpSt → HodgeComparisonCompatibility → ThetaUnifAV → CmpPair := by sorry
