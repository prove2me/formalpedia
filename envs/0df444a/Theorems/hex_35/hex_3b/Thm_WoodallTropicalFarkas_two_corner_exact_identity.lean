-- Prove2me | Theorems.hex_35.hex_3b.Thm_WoodallTropicalFarkas_two_corner_exact_identity
-- name    : WoodallTropicalFarkas.two_corner_exact_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:46:00.968371+00:00
-- url     : https://prove2.me/theorems/353b1ad4-c531-5d22-bcba-75d9bc31e41f
-- title:
--   Two corner exact identity: Theorem 15 (2-Corner Comparable Cut {(0,0),(1,0)} WITH ARBITRARY b2, b3 >= 0):
-- statement:
--   Theorem 15 (2-Corner Comparable Cut {(0,0),(1,0)} WITH ARBITRARY b2, b3 >= 0):
--       Phi = Md(0, c=0) + m12 + b3 >= 1 identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.two_corner_exact_identity` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L251-L257

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.two_corner_exact_identity
    (m10 m12 f0_0 f0_1 b0 b1 b2 b3 : Int)
    (hf0 : f0_0 + f0_1 = b0 + b1 + b2 + b3) :
    (m10 + m12) + b1 + b2 + 2 * b3 - f0_1 = (f0_0 - b0 + m10) + m12 + b3 := by sorry
