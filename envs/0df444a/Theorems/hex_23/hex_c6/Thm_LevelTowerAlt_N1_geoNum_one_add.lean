-- Prove2me | Theorems.hex_23.hex_c6.Thm_LevelTowerAlt_N1_geoNum_one_add
-- name    : LevelTowerAlt.N1.geoNum_one_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:12:59.895079+00:00
-- url     : https://prove2.me/theorems/23c67867-73b8-434d-85b6-2739fd34cbfa
-- title:
--   N1: geo Num one add
-- statement:
--   The N1 construction uses the geo Num one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/NefFibresScaledLattice.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/NefFibresScaledLattice.lean#L70-L75

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_0e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitSectionDivisorEq
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_40.hex_77.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NefFibresScaledLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt
open LevelTowerAlt.N1
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]

theorem LevelTowerAlt.N1.geoNum_one_add (W : Ideal (MRing J)) (a b : K → ℤ) :
    geoNum 1 W (fun _ => a + b) = geoNum 1 W (fun _ => a) + geoNum 1 W (fun _ => b) := by sorry
