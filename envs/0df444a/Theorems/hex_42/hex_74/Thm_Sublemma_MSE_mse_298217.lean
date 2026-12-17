-- Prove2me | Theorems.hex_42.hex_74.Thm_Sublemma_MSE_mse_298217
-- name    : Sublemma.MSE.mse_298217
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:12.408884+00:00
-- url     : https://prove2.me/theorems/4274c01a-5c05-56ca-a0b1-98745e903bc3
-- title:
--   Finite snapshots of the two-state turmite
-- statement:
--   # Finite snapshots of the two-state turmite
--
--   Source: https://math.stackexchange.com/questions/298217
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   We check finite snapshots of the last two-state rule displayed in
--   the question. The grid starts unpainted, and the head starts at
--   the origin facing north in state zero. Each step writes the color,
--   turns, updates the state, and moves one cell in the new direction.
-- source:
--   https://math.stackexchange.com/questions/298217

import Mathlib
import Definitions.hex_fe.hex_8e.Def_Sublemma_Rem_mse_298217

set_option autoImplicit false

open Problem

namespace Sublemma.MSE
theorem mse_298217 :
    snapshot 50 = ((1,-1),0,false,7) ∧
    snapshot 100 = ((0,0),1,true,9) ∧
    snapshot 200 = ((-1,1),0,false,13) := by sorry
end Sublemma.MSE
