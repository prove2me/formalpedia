-- Prove2me | Theorems.hex_47.hex_51.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_analyticAt_poly_855e645aee0e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_analyticAt_poly_855e645aee0e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:33.126688+00:00
-- url     : https://prove2.me/theorems/475124a3-893c-5e8b-9bec-e92f9f779397
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound analytic At poly 855e645aee0e: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound analytic At poly 855e645aee
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound analytic At poly 855e645aee0e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound analytic At poly 855e645aee0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartBergmanBound.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartBergmanBound.lean#L71-L80

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_4b.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartBergman
import Definitions.hex_9a.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexTaylor
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_05.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartBergmanBound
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
open MeasureTheory Set Filter Topology Asymptotics ReciprocityTheory.AnForm Matrix
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartBergmanBound

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_analyticAt_poly_855e645aee0e {D : ℕ} (a : Fin D → ℂ) (b : Matrix (Fin D) (Fin D) ℂ) (z : Fin D → ℂ) :
    AnalyticAt ℂ (fun z : Fin D → ℂ => a ⬝ᵥ z + z ⬝ᵥ (b *ᵥ z)) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartBergmanBound».«analyticAt_poly» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_analyticAt_poly_855e645aee0e
