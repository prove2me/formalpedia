-- Prove2me | Theorems.hex_28.hex_8a.Thm_Kyprianou_Ch06_Bridges_survivingAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.survivingAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:20:38.907503+00:00
-- url     : https://prove2.me/theorems/288a6839-e618-514f-9409-5cfb611c99f3
-- title:
--   Surviving set is unchanged by adding zero on the right
-- statement:
--   Adding zero to a local-time label does not change the surviving event. This is the right-addition dual of the proved left-addition fact and is used when the tail shift subtracts then restores the same label.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: strict-tail regeneration needs tail-shift label algebra. Small step toward e7998f18.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.survivingAddZeroV2 {Omega : Type} (life : Omega → WithTop NNReal) (s : NNReal) : {w : Omega | (((s + 0 : NNReal) : WithTop NNReal)) < life w} = {w : Omega | (s : WithTop NNReal) < life w} := by sorry
