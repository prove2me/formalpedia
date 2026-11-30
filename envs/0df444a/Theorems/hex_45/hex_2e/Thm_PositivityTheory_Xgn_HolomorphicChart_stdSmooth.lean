-- Prove2me | Theorems.hex_45.hex_2e.Thm_PositivityTheory_Xgn_HolomorphicChart_stdSmooth
-- name    : PositivityTheory.Xgn.HolomorphicChart.stdSmooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:21:46.564064+00:00
-- url     : https://prove2.me/theorems/452e3adc-1803-4ad9-a5b5-c2967457619c
-- title:
--   Holomorphic Chart: std Smooth
-- statement:
--   The Holomorphic Chart construction uses the std Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsHolomorphicChartAtPoint.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsHolomorphicChartAtPoint.lean#L54-L65

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint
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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HolomorphicChart

theorem PositivityTheory.Xgn.HolomorphicChart.stdSmooth {K A A' : Type} [Field K] [CommRing A] [Algebra K A] [CommRing A'] [Algebra K A'] [Algebra A A']
    [IsScalarTower K A A'] (g : A) [IsLocalization.Away g A'] [Algebra.Smooth K A] [Nontrivial A] {d : ℕ} (z : Fin d → A)
    (hli : LinearIndependent A (fun i => KaehlerDifferential.D K A (z i)))
    (hsp : Submodule.span A (Set.range fun i => KaehlerDifferential.D K A (z i)) = ⊤) :
    Algebra.IsStandardSmoothOfRelativeDimension d K A' := by sorry
