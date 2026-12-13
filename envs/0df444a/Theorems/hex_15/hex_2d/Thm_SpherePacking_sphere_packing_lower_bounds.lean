-- Prove2me | Theorems.hex_15.hex_2d.Thm_SpherePacking_sphere_packing_lower_bounds
-- name    : SpherePacking.sphere_packing_lower_bounds
-- status  : Open
-- author  : @LG
-- created : 2026-12-13T01:32:51.85035+00:00
-- url     : https://prove2.me/theorems/152dafc8-4dd4-57d2-8018-500bafe8119b
-- title:
--   Lower bounds — root lattices achieve the densities (R2 H1, proved)
-- statement:
--   The root lattices D4,D5,E6,E7 (scaled to minimal vector 2) give packings whose densities are the stated constants, so each constant is <= the maximal density. Reduction R2 H1, proved.
-- source:
--   https://lefttosolve.com/p/wp-sphere-packing ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wp-sphere-packing.lean

import Mathlib
import Definitions.hex_2c.hex_18.Def_SpherePacking_Defs

namespace SpherePacking
theorem sphere_packing_lower_bounds :
    Real.pi ^ 2 / 16 ≤ spherePackingDensity 4 ∧
      Real.pi ^ 2 * Real.sqrt 2 / 30 ≤ spherePackingDensity 5 ∧
      Real.pi ^ 3 / (48 * Real.sqrt 3) ≤ spherePackingDensity 6 ∧
      Real.pi ^ 3 / 105 ≤ spherePackingDensity 7 := by sorry
end SpherePacking
