-- Prove2me | Theorems.hex_15.hex_39.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_dens_trans_eb00675478ce
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_dens_trans_eb00675478ce
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:16:21.276948+00:00
-- url     : https://prove2.me/theorems/1539452b-a289-51f0-98fa-e797a8eb94d7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum dens trans eb00675478ce: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum dens trans eb00675478ce
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum dens trans eb00675478ce construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum dens trans eb00675478ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L166-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L166-L212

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_dens_trans_eb00675478ce (dV : SmoothVolume A) (j k : Fin A.n) {y : Fin D → ℂ}
    (hy : y ∈ ((A.chart j).symm.trans (A.chart k)).source) :
    dV.dens j y = Complex.normSq (jacC ((A.chart j).symm.trans (A.chart k)) y).det *
      dV.dens k (((A.chart j).symm.trans (A.chart k)) y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanDensChartSum».«dens_trans» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_dens_trans_eb00675478ce
