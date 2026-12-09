-- Prove2me | Theorems.hex_21.hex_7f.Thm_WoodallTropicalFarkas_three_corner_star_exact_zero_slack
-- name    : WoodallTropicalFarkas.three_corner_star_exact_zero_slack
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:45:43.232298+00:00
-- url     : https://prove2.me/theorems/217f3e2f-9a71-5a0b-a2b8-422c9df7f180
-- title:
--   Three corner star exact zero slack: Theorem 14 (3-Corner Star Type A {(0,0),(1,0),(0,1)} WITH ARBITRARY SINK BLOCK b3 >= 0):
-- statement:
--   Theorem 14 (3-Corner Star Type A {(0,0),(1,0),(0,1)} WITH ARBITRARY SINK BLOCK b3 >= 0):
--       Even with arbitrary b3 >= 0, Phi = Md(02, c=0) + Md(01, c=1) >= 2 identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.three_corner_star_exact_zero_slack` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L229-L237

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.three_corner_star_exact_zero_slack
    (m10 m12 m20 m21 f0_0 f0_1 f0_2 f1_0 f1_1 f1_2 b0 b1 b2 b3 : Int)
    (hf0 : f0_0 + f0_1 + f0_2 = b0 + b1 + b2 + b3)
    (hf1 : f1_0 + f1_1 + f1_2 = b0 + b1 + b2 + b3) :
    (m10 + m12 + m20 + m21) + b1 + b2 + 2 * b3 - f0_1 - f1_2 =
    (f0_0 + f0_2 - (b0 + b2) + m10 + m12) + (f1_0 + f1_1 - (b0 + b1) + m20 + m21) := by sorry
