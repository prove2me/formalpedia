-- Prove2me | Theorems.hex_2a.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_integral_chart_term_1b5dd9d9096c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_integral_chart_term_1b5dd9d9096c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:32.971714+00:00
-- url     : https://prove2.me/theorems/2a2cba1f-30a7-53d4-b155-979e3449908e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum integral chart term 1b5dd9d9096c: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum integral chart ter
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum integral chart term 1b5dd9d9096c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum integral chart term 1b5dd9d9096c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L326-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L326-L356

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_integral_chart_term_1b5dd9d9096c (W : Weight L) (dV : SmoothVolume A) (P : ChartPartition A)
    (g : X → ℝ) (hg : Continuous g) (j : Fin A.n) :
    ∫ x, P.χ j x * g x * bergmanDens W dV x ∂dV.μ =
      (∫ y in (A.chart j).target, P.χ j ((A.chart j).symm y) * g ((A.chart j).symm y) *
        chernTopDens W j y) / (D.factorial : ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanDensChartSum».«integral_chart_term» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_integral_chart_term_1b5dd9d9096c
