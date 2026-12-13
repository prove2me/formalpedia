-- Prove2me | Theorems.hex_08.hex_b8.Thm_Gadjev2026Hardy_hasDerivAt_antideriv
-- name    : Gadjev2026Hardy.hasDerivAt_antideriv
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:23.85223+00:00
-- url     : https://prove2.me/theorems/08b8b26e-881a-5cdc-81c5-57f4114f3d44
-- title:
--   q x^(1/q) sin(alpha ln x) is an antiderivative of f*
-- statement:
--   For p > 1 and x > 0, the derivative of q x^(1/q) sin(alpha ln x) is f*(x).
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Section 3

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem hasDerivAt_antideriv {p α x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    HasDerivAt (fun y => conjExp p * y ^ (1 / conjExp p) * Real.sin (α * Real.log y))
      (fStar p α x) x := by
  sorry

end Gadjev2026Hardy
