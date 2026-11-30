-- Prove2me | Theorems.hex_3e.hex_81.Thm_PositivityTheory_UnitarySelfGeneration_RC_nrm_mul
-- name    : PositivityTheory.UnitarySelfGeneration.RC.nrm_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:17:48.535027+00:00
-- url     : https://prove2.me/theorems/3e8138b0-b57f-5e27-a454-f6f8423ea3ce
-- title:
--   RC: nrm mul
-- statement:
--   The RC construction uses the nrm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/RCombine.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/RCombine.lean#L25-L29

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
import Definitions.hex_76.hex_0b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RSnc
import Definitions.hex_02.hex_d7.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_REnlarge
import Definitions.hex_1a.hex_e4.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_FderivAffCoordZero
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_36.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularizationStatement
import Definitions.hex_e8.hex_ec.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RCombine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open PositivityTheory.UnitarySelfGeneration.RC
open HolomorphicMinorCharts
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem PositivityTheory.UnitarySelfGeneration.RC.nrm_mul (L L' : LocPot X) (s s' : X → X → ℂ) (x y : X) :
    ‖s x y * s' x y‖ * Real.exp (-(L + L').φ x y) =
      (‖s x y‖ * Real.exp (-L.φ x y)) * (‖s' x y‖ * Real.exp (-L'.φ x y)) := by sorry
