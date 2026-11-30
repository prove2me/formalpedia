-- Prove2me | Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Theta_one_notMem_bigCellGL2_7f38e5390fc3
-- name    : P2M_GroundTheory_Heights__Theta_one_notMem_bigCellGL2_7f38e5390fc3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:33.049118+00:00
-- url     : https://prove2.me/theorems/415a297f-fcc5-536d-a008-5d71e6aee1bf
-- title:
--   P2 M Ground Theory Heights  Theta one not Mem big Cell GL2 7f38e5390fc3: P2 M Ground Theory Heights  Theta one not Mem big Cell GL2 7f38e5390fc3
-- statement:
--   The P2 M Ground Theory Heights  Theta one not Mem big Cell GL2 7f38e5390fc3 construction uses the P2 M Ground Theory Heights  Theta one not Mem big Cell GL2 7f38e5390fc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L42-L43

import Mathlib
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open scoped Pointwise

theorem P2M_GroundTheory_Heights__Theta_one_notMem_bigCellGL2_7f38e5390fc3 (K : Type*) [Field K] : (1 : GL (Fin 2) K) ∉ bigCellGL2 K := by sorry

alias «GroundTheory».«Heights₂».«Theta».«one_notMem_bigCellGL2» := P2M_GroundTheory_Heights__Theta_one_notMem_bigCellGL2_7f38e5390fc3
