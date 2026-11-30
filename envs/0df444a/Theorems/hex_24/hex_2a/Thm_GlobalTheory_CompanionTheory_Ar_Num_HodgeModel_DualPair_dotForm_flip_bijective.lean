-- Prove2me | Theorems.hex_24.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Num_HodgeModel_DualPair_dotForm_flip_bijective
-- name    : GlobalTheory.CompanionTheory.Ar.Num.HodgeModel.DualPair.dotForm_flip_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:00:35.697807+00:00
-- url     : https://prove2.me/theorems/242ac9f2-9753-5655-aecb-1b764f3b8252
-- title:
--   Dual Pair: dot Form flip bijective
-- statement:
--   The Dual Pair construction uses the dot Form flip bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagPairChartBundleCompat.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagPairChartBundleCompat.lean#L41-L50

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualRevDualRev
import Definitions.hex_ac.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeFlagFrameStatement
import Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleFinitelyGeneratedStatement
import Definitions.hex_bc.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleLatticeGeneratorsStatement
import Definitions.hex_e9.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleLocalGenerationStatement
import Definitions.hex_43.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsReversedDualBasisStatement
import Definitions.hex_9e.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReversedDualTriangularStatement
import Definitions.hex_a7.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagPairChartBundleCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Num.HodgeModel
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HodgeModel GlobalTheory.CompanionTheory.Ar.Num.HodgeModel.DualPair
open GroundTheory.Heights₂.Heights.NumbersDVR (IsVerticalDivisor ratDiv)

theorem GlobalTheory.CompanionTheory.Ar.Num.HodgeModel.DualPair.dotForm_flip_bijective (Ω : Type) [Field Ω] (r : ℕ) : Function.Bijective (dotForm Ω r).flip := by sorry
