-- Prove2me | Theorems.hex_09.hex_e8.Thm_LeeHildebrand2026_ex1_G1
-- name    : LeeHildebrand2026.ex1_G1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:27:07.600937+00:00
-- url     : https://prove2.me/theorems/09e881c3-cc06-546c-a36f-6043e295e612
-- title:
--   Step (G1): t1 of player 2 is never a pure best response
-- statement:
--   Against every pure strategy of player 1, strategy t1 of player 2 earns strictly less than t2 or t3.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3.2, step (G1)

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex1_G1 : ∀ i : Fin 4, ex1B i 1 < ex1B i 2 ∨ ex1B i 1 < ex1B i 3 := by sorry

end LeeHildebrand2026
