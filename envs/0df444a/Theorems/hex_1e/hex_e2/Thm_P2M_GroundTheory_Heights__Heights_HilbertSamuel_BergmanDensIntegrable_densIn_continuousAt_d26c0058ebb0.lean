-- Prove2me | Theorems.hex_1e.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_densIn_continuousAt_d26c0058ebb0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_densIn_continuousAt_d26c0058ebb0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:43.762176+00:00
-- url     : https://prove2.me/theorems/1ee28529-583a-589d-b0b6-41cc582ea757
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable dens In continuous At d26c0058ebb0: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable dens In contin
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable dens In continuous At d26c0058ebb0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable dens In continuous At d26c0058ebb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensIntegrable.lean#L241-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensIntegrable.lean#L241-L256

import Mathlib
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_60.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensIntegrable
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable [MeasurableSpace X] [BorelSpace X]
variable {L : HolLineBundle A}
omit [BorelSpace X]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_densIn_continuousAt_d26c0058ebb0 (W : Weight L) (dV : SmoothVolume A) (j : Fin A.n) {x : X}
    (hx : x ∈ (A.chart j).source) : ContinuousAt (densIn W dV j) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanDensIntegrable».«densIn_continuousAt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_densIn_continuousAt_d26c0058ebb0
