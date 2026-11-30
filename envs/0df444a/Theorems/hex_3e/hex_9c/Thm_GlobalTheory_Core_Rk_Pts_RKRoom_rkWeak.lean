-- Prove2me | Theorems.hex_3e.hex_9c.Thm_GlobalTheory_Core_Rk_Pts_RKRoom_rkWeak
-- name    : GlobalTheory.Core.Rk.Pts.RKRoom.rkWeak
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:42:56.188986+00:00
-- url     : https://prove2.me/theorems/3e9c2407-f879-5d93-858c-56913d7b8d41
-- title:
--   RKRoom: rk Weak
-- statement:
--   The RKRoom construction uses the rk Weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L281-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L281-L285

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
open GlobalTheory.Core.Rk.Pts
variable {F : Pts}

theorem GlobalTheory.Core.Rk.Pts.RKRoom.rkWeak {ε : ℝ} (h : F.RKRoom ε) (hε : 0 < ε) : F.RKWeak ε := by sorry
