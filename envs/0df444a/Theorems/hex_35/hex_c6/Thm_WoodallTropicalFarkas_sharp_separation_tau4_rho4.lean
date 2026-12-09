-- Prove2me | Theorems.hex_35.hex_c6.Thm_WoodallTropicalFarkas_sharp_separation_tau4_rho4
-- name    : WoodallTropicalFarkas.sharp_separation_tau4_rho4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:47:25.648011+00:00
-- url     : https://prove2.me/theorems/35c6e4e5-22de-5ec3-8b2c-8bdb106350b1
-- title:
--   Sharp separation tau4 rho4: Theorem 23 (Exact Sharpness at tau = 4, rho = 4 — 36-Vertex Simple Chain):
-- statement:
--   Theorem 23 (Exact Sharpness at tau = 4, rho = 4 — 36-Vertex Simple Chain):
--       a=[5,3,5,3], b=[6,4,6,4], M[3,0]=3 gives exact chain Tropical Farkas defect Phi = -2 < 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.sharp_separation_tau4_rho4` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L434-L443

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.sharp_separation_tau4_rho4 :
    let phi : Int :=
      3
      + (0 * 6 + 1 * 4 + 2 * 6 + 3 * 4)
      - (0 * 5 + 1 * 3 + 2 * 5 + 3 * 3)
      - (0 + 3 + (1 + 4) + (0 + 0 + 3))
    phi = -2 := by sorry
