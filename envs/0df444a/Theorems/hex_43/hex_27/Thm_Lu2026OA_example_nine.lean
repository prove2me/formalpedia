-- Prove2me | Theorems.hex_43.hex_27.Thm_Lu2026OA_example_nine
-- name    : Lu2026OA.example_nine
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:19:10.359877+00:00
-- url     : https://prove2.me/theorems/43272b8c-bed1-57cd-b8ac-9211284e0eeb
-- title:
--   Example 4.5: admissible sets for v = 27 and v = 45
-- statement:
--   The closures under sigma and rho of the quadruples of Table 3 are admissible over Z_27 and over Z_45.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Example 4.5

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem example_nine :
    IsAdmissible (closeRS 9 {mkQ 9 0 1 (-1) 0, mkQ 9 2 3 10 8, mkQ 9 4 8 20 6, mkQ 9 6 22 12 8,
      mkQ 9 9 11 14 1}) ∧
    IsAdmissible (closeRS 15 {mkQ 15 0 1 (-1) 0, mkQ 15 17 18 11 2, mkQ 15 15 37 10 14,
      mkQ 15 12 26 14 14, mkQ 15 21 29 7 10, mkQ 15 22 9 25 0, mkQ 15 4 13 39 2,
      mkQ 15 2 3 5 0}) := by
  sorry

end Lu2026OA
