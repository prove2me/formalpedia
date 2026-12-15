-- Prove2me | Theorems.hex_2f.hex_c3.Thm_ElliottHalberstam_elliottHalberstamConjecture_iff_theta
-- name    : ElliottHalberstam.elliottHalberstamConjecture_iff_theta
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:18.489918+00:00
-- url     : https://prove2.me/theorems/2fc39a17-e722-50c6-a92e-93edd4cf5058
-- title:
--   The π form of the Elliott–Halberstam conjecture is equivalent to the ϑ form
-- statement:
--   **The `π` form of the Elliott–Halberstam conjecture is equivalent to the `ϑ` form.**
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Equivalence.lean#L454-L467

import Mathlib
import Definitions.hex_2f.hex_12.Def_EH_ThetaFormMore
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.elliottHalberstamConjecture_iff_theta :
    ElliottHalberstamConjecture ↔ ElliottHalberstamConjectureTheta := by sorry
