-- Prove2me | Theorems.hex_35.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedKleiman_atDim_of_steps_0f1ed53f0e89
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedKleiman_atDim_of_steps_0f1ed53f0e89
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:31.894041+00:00
-- url     : https://prove2.me/theorems/35439030-8004-53dc-9535-1589366985d3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Kleiman at Dim of steps 0f1ed53f0e89: P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Kleiman at Dim of steps 0f1ed53f0e89
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Kleiman at Dim of steps 0f1ed53f0e89 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Kleiman at Dim of steps 0f1ed53f0e89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMixedKleiman.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMixedKleiman.lean#L11-L33

import Mathlib
import Definitions.hex_da.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleiman
import Definitions.hex_b1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleimanLow
import Definitions.hex_27.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleimanTop
import Definitions.hex_a0.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMixedKleiman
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
open ReciprocityTheory.ChartRestriction.G.Geo

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedKleiman_atDim_of_steps_0f1ed53f0e89 (hL : MixedKleimanLow.Statement) (hT : MixedKleimanTop.Statement) :
    ∀ d, MixedKleiman.AtDim d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MixedKleiman».«atDim_of_steps» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedKleiman_atDim_of_steps_0f1ed53f0e89
