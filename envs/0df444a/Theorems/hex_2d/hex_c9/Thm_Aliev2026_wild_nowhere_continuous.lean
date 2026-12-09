-- Prove2me | Theorems.hex_2d.hex_c9.Thm_Aliev2026_wild_nowhere_continuous
-- name    : Aliev2026.wild_nowhere_continuous
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:08:52.350563+00:00
-- url     : https://prove2.me/theorems/2dc994b7-bc68-5659-b2e1-b695854b0fd4
-- title:
--   Wild profiles are nowhere continuous
-- statement:
--   If D is a nonzero Q-derivation of R and c is nonzero, the function v -> c D(v)^2 is continuous at no point.
-- source:
--   R. A. Aliev, A Counterexample to a Smoothness Problem for Sums of Ridge Functions, arXiv:2612.10456v1 (2026), Section 3

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib

namespace Aliev2026

theorem wild_nowhere_continuous (D : Derivation ℚ ℝ ℝ) (hD : D ≠ 0) {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    ¬ ContinuousAt (fun v => c * D v ^ 2) u := by sorry

end Aliev2026
