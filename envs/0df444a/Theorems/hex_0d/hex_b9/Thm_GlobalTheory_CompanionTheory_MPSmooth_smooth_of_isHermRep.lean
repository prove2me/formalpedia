-- Prove2me | Theorems.hex_0d.hex_b9.Thm_GlobalTheory_CompanionTheory_MPSmooth_smooth_of_isHermRep
-- name    : GlobalTheory.CompanionTheory.MPSmooth.smooth_of_isHermRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:00:24.815583+00:00
-- url     : https://prove2.me/theorems/0db9a8ab-d02a-55e2-ad80-81990e8eb153
-- title:
--   MPSmooth: smooth of is Herm Rep
-- statement:
--   The MPSmooth construction uses the smooth of is Herm Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianLineBundleSmooth.lean#L22-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianLineBundleSmooth.lean#L22-L73

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_c5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapPrBPtMP
import Definitions.hex_8c.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePointOfNonvanishingCoordsStatement
import Definitions.hex_2e.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectiveChartHolomorphicCoordinatesStatement
import Definitions.hex_0d.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicSectionSmoothCompositionStatement
import Definitions.hex_c1.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianLineBundleSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GlobalTheory
set_option autoImplicit false
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPSmooth

theorem GlobalTheory.CompanionTheory.MPSmooth.smooth_of_isHermRep : ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (M : HermLB (mpStr ℤ m n)) (A : Geo.HermLine (Bk n)),
    IsHermRep M A → Geo.IsSmoothHerm A := by sorry
