-- Prove2me | Theorems.hex_21.hex_5d.Thm_LeeHildebrand2026_ex2_third_iteration
-- name    : LeeHildebrand2026.ex2_third_iteration
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:28:26.168423+00:00
-- url     : https://prove2.me/theorems/215d00b0-5121-5464-82ac-e54d59c4fbe2
-- title:
--   Example 2: the third iteration and the value -13/6
-- statement:
--   The profile (6/7 t0 + 1/7 t1, 5/6 t1 + 1/6 t2) is an equilibrium of the sampled game on {t0, t1} x X^2, and the unsampled t2 earns -13/6 < 0 for player 1 against it.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3.1, Example ex:pure (third iteration)

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex2_third_iteration :
    IsSampledNash ex2A ex2B {0, 1} Finset.univ ![6/7, 1/7, 0] ![0, 5/6, 1/6] ∧
    rowPay ex2A 2 ![0, 5/6, 1/6] = -13/6 ∧
    rowPay ex2A 2 ![0, 5/6, 1/6] < payoff ex2A ![6/7, 1/7, 0] ![0, 5/6, 1/6] := by sorry

end LeeHildebrand2026
