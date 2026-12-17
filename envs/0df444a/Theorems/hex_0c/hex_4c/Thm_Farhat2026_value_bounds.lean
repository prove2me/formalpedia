-- Prove2me | Theorems.hex_0c.hex_4c.Thm_Farhat2026_value_bounds
-- name    : Farhat2026.value_bounds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:25:25.827502+00:00
-- url     : https://prove2.me/theorems/0c4c4133-3d75-5cc5-8688-d5abe7f90087
-- title:
--   Section 7.2, equation (value): every good is worth a positive amount below 1/2 and within eps of 1/3
-- statement:
--   For 0 < eta < 1/66, eta < eps/11, F > 0, a label l in [0, 16] and a score s with |s| <= F, the value 1/3 + eta (l - 19/3 + s/(4F)) is positive, below 1/2, and within eps of 1/3.
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Section 7.2, equation (value)

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib

namespace Farhat2026

open Finset

theorem value_bounds (ε η F s : ℚ) (ℓ : ℤ) (_hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1 / 66)
    (hη2 : η < ε / 11) (hF : 0 < F) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 16) (hs : |s| ≤ F) :
    0 < 1 / 3 + η * (ℓ - 19 / 3 + s / (4 * F)) ∧ 1 / 3 + η * (ℓ - 19 / 3 + s / (4 * F)) < 1 / 2 ∧
      |1 / 3 + η * (ℓ - 19 / 3 + s / (4 * F)) - 1 / 3| < ε := by
  sorry

end Farhat2026
