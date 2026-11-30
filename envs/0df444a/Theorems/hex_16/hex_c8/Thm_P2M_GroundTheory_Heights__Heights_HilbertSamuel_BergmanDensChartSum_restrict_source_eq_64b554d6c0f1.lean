-- Prove2me | Theorems.hex_16.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_restrict_source_eq_64b554d6c0f1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_restrict_source_eq_64b554d6c0f1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:38.979353+00:00
-- url     : https://prove2.me/theorems/16c8ad10-ad70-5a53-97d0-d92da63c3680
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum restrict source eq 64b554d6c0f1: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum restrict source eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum restrict source eq 64b554d6c0f1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum restrict source eq 64b554d6c0f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L281-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L281-L313

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ENNReal ContDiff ComplexConjugate Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable [MeasurableSpace X] [BorelSpace X]
variable {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_restrict_source_eq_64b554d6c0f1 (dV : SmoothVolume A) (j : Fin A.n) :
    dV.μ.restrict (A.chart j).source =
      ((volume.restrict (A.chart j).target).withDensity
        fun y => ENNReal.ofReal (dV.dens j y)).map (A.chart j).symm := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanDensChartSum».«restrict_source_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_restrict_source_eq_64b554d6c0f1
