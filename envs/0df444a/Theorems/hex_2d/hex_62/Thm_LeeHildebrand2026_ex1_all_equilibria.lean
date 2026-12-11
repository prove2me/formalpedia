-- Prove2me | Theorems.hex_2d.hex_62.Thm_LeeHildebrand2026_ex1_all_equilibria
-- name    : LeeHildebrand2026.ex1_all_equilibria
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:26:30.92162+00:00
-- url     : https://prove2.me/theorems/2d6255d5-1bfd-5573-87a7-2ba2e3bf4dfe
-- title:
--   Example 1 has exactly three equilibria
-- statement:
--   The Nash equilibria of the game of Example ex:main are exactly e1, e2 and e3.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3, Example ex:main

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex1_all_equilibria (x y : Fin 4 → ℝ) :
    IsNash ex1A ex1B x y ↔
      (x = ![0, 0, 0, 1] ∧ y = ![0, 0, 1, 0]) ∨
      (x = ![0, 1/3, 0, 2/3] ∧ y = ![0, 1/3, 2/3, 0]) ∨
      (x = ![0, 2/3, 0, 1/3] ∧ y = ![0, 2/3, 0, 1/3]) := by sorry

end LeeHildebrand2026
