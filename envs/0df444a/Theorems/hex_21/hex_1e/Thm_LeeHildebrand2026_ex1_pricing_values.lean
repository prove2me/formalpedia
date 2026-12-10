-- Prove2me | Theorems.hex_21.hex_1e.Thm_LeeHildebrand2026_ex1_pricing_values
-- name    : LeeHildebrand2026.ex1_pricing_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:27:45.968119+00:00
-- url     : https://prove2.me/theorems/211e0644-f37a-50b5-847e-58592fdda51f
-- title:
--   Example 1: the values 3/2, 1, 1
-- statement:
--   Against the belief 1/2 t1 + 1/2 t3 of player 1, strategies t1, t2, t3 of player 2 earn 3/2, 1 and 1.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 4, discussion after Definition def:pricing

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex1_pricing_values :
    rowPay (fun j i => ex1B i j) 1 ![0, 1/2, 0, 1/2] = 3/2 ∧
    rowPay (fun j i => ex1B i j) 2 ![0, 1/2, 0, 1/2] = 1 ∧
    rowPay (fun j i => ex1B i j) 3 ![0, 1/2, 0, 1/2] = 1 := by sorry

end LeeHildebrand2026
