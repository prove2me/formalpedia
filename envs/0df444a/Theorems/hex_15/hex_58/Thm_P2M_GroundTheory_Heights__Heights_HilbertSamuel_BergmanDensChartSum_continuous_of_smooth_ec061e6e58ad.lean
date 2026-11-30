-- Prove2me | Theorems.hex_15.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_continuous_of_smooth_ec061e6e58ad
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_continuous_of_smooth_ec061e6e58ad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:10:32.340056+00:00
-- url     : https://prove2.me/theorems/15582080-4dd9-54e6-9c77-0dbc39ee4630
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum continuous of smooth ec061e6e58ad: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum continuous of smo
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum continuous of smooth ec061e6e58ad construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum continuous of smooth ec061e6e58ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L269-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L269-L279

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
omit [MeasurableSpace X] [BorelSpace X]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_continuous_of_smooth_ec061e6e58ad {f : X → ℝ} (hf : A.Smooth f) : Continuous f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanDensChartSum».«continuous_of_smooth» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_continuous_of_smooth_ec061e6e58ad
