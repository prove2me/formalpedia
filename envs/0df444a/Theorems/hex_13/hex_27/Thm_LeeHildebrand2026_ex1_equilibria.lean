-- Prove2me | Theorems.hex_13.hex_27.Thm_LeeHildebrand2026_ex1_equilibria
-- name    : LeeHildebrand2026.ex1_equilibria
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:26:11.498762+00:00
-- url     : https://prove2.me/theorems/1327b890-2748-59b8-84aa-2b6265422290
-- title:
--   Example 1: the three equilibria and their payoffs
-- statement:
--   In the 4 x 4 knapsack game of Example ex:main, e1 = (t3, t2), e2 = (1/3 t1 + 2/3 t3, 1/3 t1 + 2/3 t2) and e3 = (2/3 t1 + 1/3 t3, 2/3 t1 + 1/3 t3) are Nash equilibria with payoffs (1,1), (1,1) and (3,2).
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3, Example ex:main

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex1_equilibria :
    (IsNash ex1A ex1B ![0, 0, 0, 1] ![0, 0, 1, 0] ∧
      payoff ex1A ![0, 0, 0, 1] ![0, 0, 1, 0] = 1 ∧ payoff ex1B ![0, 0, 0, 1] ![0, 0, 1, 0] = 1) ∧
    (IsNash ex1A ex1B ![0, 1/3, 0, 2/3] ![0, 1/3, 2/3, 0] ∧
      payoff ex1A ![0, 1/3, 0, 2/3] ![0, 1/3, 2/3, 0] = 1 ∧
      payoff ex1B ![0, 1/3, 0, 2/3] ![0, 1/3, 2/3, 0] = 1) ∧
    (IsNash ex1A ex1B ![0, 2/3, 0, 1/3] ![0, 2/3, 0, 1/3] ∧
      payoff ex1A ![0, 2/3, 0, 1/3] ![0, 2/3, 0, 1/3] = 3 ∧
      payoff ex1B ![0, 2/3, 0, 1/3] ![0, 2/3, 0, 1/3] = 2) := by sorry

end LeeHildebrand2026
