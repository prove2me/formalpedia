-- Prove2me | Theorems.hex_46.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_gaussDiscMass_pos_2f403243cf93
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_gaussDiscMass_pos_2f403243cf93
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:27:21.57403+00:00
-- url     : https://prove2.me/theorems/46dfec8d-c337-5d50-9fa3-8755ae4675a6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel gauss Disc Mass pos 2f403243cf93: P2 M Ground Theory Heights  Heights Hilbert Samuel gauss Disc Mass pos 2f403243cf93
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel gauss Disc Mass pos 2f403243cf93 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel gauss Disc Mass pos 2f403243cf93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PUniformBergmanBound.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PUniformBergmanBound.lean#L13-L21

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_a6.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartCover
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnifBergmanLocal
import Definitions.hex_14.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUniformBergmanBound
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_gaussDiscMass_pos_2f403243cf93 {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 < R) : 0 < gaussDiscMass lam R := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«gaussDiscMass_pos» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_gaussDiscMass_pos_2f403243cf93
