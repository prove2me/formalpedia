-- Prove2me | Theorems.hex_09.hex_0d.Thm_LevelTowerAlt_Ample_maDensity_one
-- name    : LevelTowerAlt.Ample.maDensity_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:31.095357+00:00
-- url     : https://prove2.me/theorems/090de115-2bd7-5f12-8115-3b9161e1fa42
-- title:
--   Ample: ma Density one
-- statement:
--   The Ample construction uses the ma Density one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/AmpleGenericFibreOfCombination.lean#L39-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/AmpleGenericFibreOfCombination.lean#L39-L54

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_b2.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesStep
import Definitions.hex_1f.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSheetHessPSD
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_51.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreAssembly
import Definitions.hex_30.hex_29.Def_Development_WeilBound_CoreStatements_FlagImmersions_ArithmeticIntersectionDivisorSupport
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinearStatement
import Definitions.hex_5a.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionDivisorSupportStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_a4.hex_e5.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenFibreExists
import Definitions.hex_98.hex_08.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AmpleGenericFibreOfCombination
import Theorems.hex_ad.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_maDensity_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.Ample
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem LevelTowerAlt.Ample.maDensity_one (f : (Fin 1 → ℂ) → ℝ) (y : Fin 1 → ℂ) :
    maDensity (fun _ : Fin 1 => f) y = 2 / Real.pi * levi f y (Pi.single 0 1) := by sorry
