-- Prove2me | Theorems.hex_0a.hex_60.Thm_ElliottHalberstam_level05005_iff_weight
-- name    : ElliottHalberstam.level05005_iff_weight
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:06.062861+00:00
-- url     : https://prove2.me/theorems/0a606cbe-95fb-5d5b-8cd4-4b3f955fd9d7
-- title:
--   EH(0.5005) is equivalent to an exceptional-weight bound
-- statement:
--   `EHLevel (1001/2000)` holds if and only if `ExceptionalWeightBound referenceLevel (1001/2000)`.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Level05005.lean#L93-L95

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.level05005_iff_weight :
    EHLevel (1001 / 2000) ↔ ExceptionalWeightBound referenceLevel (1001 / 2000) := by sorry
