-- Prove2me | Theorems.hex_2e.hex_7b.Thm_P2M_RootFieldNumerics_geoNum_one_nonneg__17ac43a6fcb9
-- name    : P2M_RootFieldNumerics_geoNum_one_nonneg__17ac43a6fcb9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:11:47.156876+00:00
-- url     : https://prove2.me/theorems/2e7b2137-59f1-570a-b1f4-0ac6893e5228
-- title:
--   P2 M Root Field Numerics geo Num one nonneg  17ac43a6fcb9: P2 M Root Field Numerics geo Num one nonneg  17ac43a6fcb9
-- statement:
--   The P2 M Root Field Numerics geo Num one nonneg  17ac43a6fcb9 construction uses the P2 M Root Field Numerics geo Num one nonneg  17ac43a6fcb9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RootModelNefFibresBase.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RootModelNefFibresBase.lean#L25-L32

import Mathlib
import Definitions.hex_98.hex_01.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExists
import Definitions.hex_11.hex_0d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagStatement
import Definitions.hex_6a.hex_91.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagHodgeStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_88.hex_68.Def_Development_WeilBound_CoreStatements_FlagImmersions_RootModelNefFibresBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree (ComponentData ComponentSetting degMu ArLimExists slX)
open RootFieldNumerics

theorem P2M_RootFieldNumerics_geoNum_one_nonneg__17ac43a6fcb9 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (W : Ideal (MRing ι))
    (a : K → ℤ) (ha : ∀ k, 0 ≤ a k) : 0 ≤ geoNum 1 W (fun _ => a) := by sorry

alias «RootFieldNumerics».«geoNum_one_nonneg'» := P2M_RootFieldNumerics_geoNum_one_nonneg__17ac43a6fcb9
