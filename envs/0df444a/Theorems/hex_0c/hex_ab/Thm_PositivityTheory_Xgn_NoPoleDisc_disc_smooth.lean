-- Prove2me | Theorems.hex_0c.hex_ab.Thm_PositivityTheory_Xgn_NoPoleDisc_disc_smooth
-- name    : PositivityTheory.Xgn.NoPoleDisc.disc_smooth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:48:11.614676+00:00
-- url     : https://prove2.me/theorems/0cab162f-7c1d-484d-bf9e-e883375585f5
-- title:
--   No Pole Disc: disc smooth
-- statement:
--   The No Pole Disc construction uses the disc smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsHolomorphicDiscAvoidingPole.lean#L87-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsHolomorphicDiscAvoidingPole.lean#L87-L138

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_d9.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueLocallyRegularFunction
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisAlt
import Definitions.hex_bd.hex_08.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicDiscAvoidingPole
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.NoPoleDisc
open PositivityTheory.Xgn.HolomorphicChart

theorem PositivityTheory.Xgn.NoPoleDisc.disc_smooth {K B : Type} [Field K] [CommRing B] [IsDomain B] [Algebra K B] (d : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension d K B] (σ : K →+* ℂ) (ψ₀ : B →+* ℂ)
    (h₀ : ψ₀.comp (algebraMap K B) = σ) {c a b : B} (hc : c ≠ 0) (ha : ψ₀ a = 0) (hb : ψ₀ b ≠ 0) :
    ∃ (ψ : (Fin 1 → ℂ) → (B →+* ℂ)) (C : ℝ), IsHolPts (ball 0 1) ψ ∧
      (∀ z ∈ ball (0 : Fin 1 → ℂ) 1, (ψ z).comp (algebraMap K B) = σ) ∧
      ∀ z ∈ punct 1 1 1, ψ z c ≠ 0 ∧ ψ z b ≠ 0 ∧ ‖ψ z a / ψ z b‖ ≤ C * ‖z 0‖ := by sorry
