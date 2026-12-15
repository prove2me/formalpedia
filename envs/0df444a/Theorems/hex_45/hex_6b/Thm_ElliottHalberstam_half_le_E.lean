-- Prove2me | Theorems.hex_45.hex_6b.Thm_ElliottHalberstam_half_le_E
-- name    : ElliottHalberstam.half_le_E
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:22.977625+00:00
-- url     : https://prove2.me/theorems/456b27a1-36ef-56f0-a50f-d833167743df
-- title:
--   If q is an odd prime with π(x) + 1 < q and 2 ≤ x, then E(x; q) ≥ 1/2
-- statement:
--   If `q` is an odd prime with `π(x) + 1 < q` and `2 ≤ x`, then `E(x; q) ≥ 1/2`.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Endpoint.lean#L26-L62

import Mathlib
import Definitions.hex_c9.hex_52.Def_EH_Endpoint

open Finset Real
open ElliottHalberstam

theorem ElliottHalberstam.half_le_E {x q : ℕ} (hq : q.Prime) (hx : 2 ≤ x) (hqx : Nat.primeCounting x + 1 < q) :
    1 / 2 ≤ E x q := by sorry
