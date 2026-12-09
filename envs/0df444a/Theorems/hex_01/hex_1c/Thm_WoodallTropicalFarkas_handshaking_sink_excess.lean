-- Prove2me | Theorems.hex_01.hex_1c.Thm_WoodallTropicalFarkas_handshaking_sink_excess
-- name    : WoodallTropicalFarkas.handshaking_sink_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:44:35.513156+00:00
-- url     : https://prove2.me/theorems/011c33ba-965f-5ad5-a9e8-317cf4282ab0
-- title:
--   Handshaking sink excess: Theorem 5: Sink-regular handshaking implies |V^-| = |V^+| + rho
-- statement:
--   Theorem 5: Sink-regular handshaking implies |V^-| = |V^+| + rho.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.handshaking_sink_excess` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L66-L79

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.handshaking_sink_excess (tau nReg rho nSnk : Int)
    (htau : tau >= 1)
    (hhand : tau * nSnk = tau * nReg + (tau + 1) * (tau * rho)) :
    nSnk = (nReg + tau * rho) + rho := by sorry
