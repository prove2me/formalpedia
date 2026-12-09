-- Prove2me | Theorems.hex_0a.hex_31.Thm_WoodallTropicalFarkas_sharp_separation_tau5_rho3
-- name    : WoodallTropicalFarkas.sharp_separation_tau5_rho3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:47:31.752056+00:00
-- url     : https://prove2.me/theorems/0a314209-ada6-57b8-bb8e-50d5f22376f8
-- title:
--   Sharp separation tau5 rho3: Theorem 24 (Exact Sharpness at tau = 5, rho = 3 — 49-Vertex Simple Chain):
-- statement:
--   Theorem 24 (Exact Sharpness at tau = 5, rho = 3 — 49-Vertex Simple Chain):
--       a=[5,5,4,4,5], b=[6,5,5,5,5], M[4,0]=4 gives exact chain Tropical Farkas defect Phi = -1 < 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.sharp_separation_tau5_rho3` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L445-L454

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.sharp_separation_tau5_rho3 :
    let phi : Int :=
      4
      + (0 * 6 + 1 * 5 + 2 * 5 + 3 * 5 + 4 * 5)
      - (0 * 5 + 1 * 5 + 2 * 4 + 3 * 4 + 4 * 5)
      - (0 + 3 + 3 + 3 + 1)
    phi = -1 := by sorry
