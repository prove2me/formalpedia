-- Prove2me | Theorems.hex_2c.hex_36.Thm_WoodallTropicalFarkas_tait_parity_odd_cycle_rainbow
-- name    : WoodallTropicalFarkas.tait_parity_odd_cycle_rainbow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:47:37.280936+00:00
-- url     : https://prove2.me/theorems/2c368b71-2014-55a4-bea1-f6293a5e2175
-- title:
--   Tait parity odd cycle rainbow: Theorem 25 (Exact Tait Parity Law for Planar Dual Woodall k = 3):
-- statement:
--   Theorem 25 (Exact Tait Parity Law for Planar Dual Woodall k = 3):
--       If the three color counts (e1, e2, e3) on a cycle C* have equal parity
--       and sum to an odd length, then every color appears at least once (3-rainbow).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.tait_parity_odd_cycle_rainbow` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L456-L464

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.tait_parity_odd_cycle_rainbow (e1 e2 e3 : Nat)
    (h12 : e1 % 2 = e2 % 2)
    (h23 : e2 % 2 = e3 % 2)
    (hodd : (e1 + e2 + e3) % 2 = 1) :
    e1 >= 1 /\ e2 >= 1 /\ e3 >= 1 := by sorry
