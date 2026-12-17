-- Prove2me | Theorems.hex_0c.hex_37.Thm_Sublemma_MO_mo_31920
-- name    : Sublemma.MO.mo_31920
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:30.888341+00:00
-- url     : https://prove2.me/theorems/0c37fbe7-a23a-5305-8239-fcec5a87d20e
-- title:
--   Constant geodesic curvature of latitudes on the round sphere
-- statement:
--   # Constant geodesic curvature of latitudes on the round sphere
--
--   Source: https://mathoverflow.net/questions/31920
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   For a latitude at height h and horizontal radius r on the unit
--   sphere, we check its spherical equation, periodicity, and constant
--   speed r. Its tangential acceleration is the ambient acceleration
--   plus r² times position. Dividing its squared length by the fourth
--   power of speed gives the constant squared geodesic curvature h²/r².
-- source:
--   https://mathoverflow.net/questions/31920

import Mathlib
import Definitions.hex_72.hex_8b.Def_Sublemma_Rem_mo_31920

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_31920 : ∀ (r h : ℝ) (hr : 0 < r) (hh : r^2+h^2 = 1) (t : ℝ),
    sqNorm (latitude r h t) = 1 ∧ latitude r h (t+2*Real.pi) = latitude r h t ∧
    sqNorm (fun i => deriv (fun s => latitude r h s i) t) = r^2 ∧
    sqNorm (tangentAcceleration r h t)/r^4 = h^2/r^2 := by sorry
end Sublemma.MO
