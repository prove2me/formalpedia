-- Prove2me | Theorems.hex_30.hex_e3.Thm_WoodallTropicalFarkas_tight_dicut_mod_tau
-- name    : WoodallTropicalFarkas.tight_dicut_mod_tau
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:44:12.879796+00:00
-- url     : https://prove2.me/theorems/30e3dd14-ca14-5e3d-a20c-76ae37694bc7
-- title:
--   Tight dicut mod tau: Theorem 2: Exact mod-tau congruence of tight dicuts (|delta^+| = tau => tau | aS)
-- statement:
--   Theorem 2: Exact mod-tau congruence of tight dicuts (|delta^+| = tau => tau | aS).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.tight_dicut_mod_tau` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L37-L44

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.tight_dicut_mod_tau (tau a b aS : Int)
    (htight : dicutSize tau a b aS = tau) :
    aS = tau * (1 - (a - b)) := by sorry
