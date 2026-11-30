-- Prove2me | Theorems.hex_32.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_continuous_splitCoord_be4ce8002feb
-- name    : P2M_GroundTheory_Heights__Heights_continuous_splitCoord_be4ce8002feb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T04:45:58.590874+00:00
-- url     : https://prove2.me/theorems/32a3eecc-f511-4259-bb60-8089285fd859
-- title:
--   P2 M Ground Theory Heights  Heights continuous split Coord be4ce8002feb: P2 M Ground Theory Heights  Heights continuous split Coord be4ce8002feb
-- statement:
--   The P2 M Ground Theory Heights  Heights continuous split Coord be4ce8002feb construction uses the P2 M Ground Theory Heights  Heights continuous split Coord be4ce8002feb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/PChartPotentialPsh.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/PChartPotentialPsh.lean#L17-L19

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_ba.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_StatementsPsh
import Definitions.hex_ea.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PshMean
import Definitions.hex_25.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PChartPotentialPsh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Metric Real MCPsh
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_continuous_splitCoord_be4ce8002feb (n m : ℕ) : Continuous (splitCoord n m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«continuous_splitCoord» := P2M_GroundTheory_Heights__Heights_continuous_splitCoord_be4ce8002feb
