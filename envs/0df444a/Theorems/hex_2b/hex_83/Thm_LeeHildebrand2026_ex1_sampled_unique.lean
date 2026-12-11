-- Prove2me | Theorems.hex_2b.hex_83.Thm_LeeHildebrand2026_ex1_sampled_unique
-- name    : LeeHildebrand2026.ex1_sampled_unique
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:26:41.226772+00:00
-- url     : https://prove2.me/theorems/2b8364c3-e10e-5793-9ee9-727f965250d0
-- title:
--   Example 1: the final sampled game has only e1
-- statement:
--   At the sample {t2, t3} x {t2, t3}, where the eSGM terminates from x_LB, the sampled game has exactly one equilibrium, e1 = (t3, t2).
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3, Proposition prop:main (iteration 2)

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex1_sampled_unique (x y : Fin 4 → ℝ) :
    IsSampledNash ex1A ex1B {2, 3} {2, 3} x y ↔ x = ![0, 0, 0, 1] ∧ y = ![0, 0, 1, 0] := by sorry

end LeeHildebrand2026
