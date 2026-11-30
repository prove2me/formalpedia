-- Prove2me | Theorems.hex_12.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_exists_mulVec_bound_6f9bddff0238
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_exists_mulVec_bound_6f9bddff0238
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:34.472142+00:00
-- url     : https://prove2.me/theorems/121983de-175d-5ebb-a61d-50285fa1efa3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound exists mul Vec bound 6f9bddff0238: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound exists mul Vec bound 6f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound exists mul Vec bound 6f9bddff0238 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound exists mul Vec bound 6f9bddff0238 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartBergmanBound.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartBergmanBound.lean#L58-L65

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_exists_mulVec_bound_6f9bddff0238 {D : ℕ} (N : Matrix (Fin D) (Fin D) ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Fin D → ℂ, ‖N *ᵥ w‖ ≤ C * ‖w‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartBergmanBound».«exists_mulVec_bound» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_exists_mulVec_bound_6f9bddff0238
