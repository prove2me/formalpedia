-- Prove2me | Theorems.hex_11.hex_86.Thm_CptpJordanHealingGoldilocksMlsi_thm03_thermal_convex_invariance
-- name    : CptpJordanHealingGoldilocksMlsi.thm03_thermal_convex_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:56:42.067898+00:00
-- url     : https://prove2.me/theorems/11864455-4f2c-56a7-9f4b-690504e45b1a
-- title:
--   Thm03 thermal convex invariance: Theorem 3: For arbitrary thermal rates (gd, gu), the combined Jordan-shifted operator
-- statement:
--   Theorem 3: For arbitrary thermal rates (gd, gu), the combined Jordan-shifted operator
--       H_inf(gd*AD + gu*UP) depends ONLY on the total rate g = gd + gu, never on temperature.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm03_thermal_convex_invariance` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L68-L74

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm03_thermal_convex_invariance (N gd gu : Int) :
    gd * (4 + 2 * (N - 2)) + gu * (4 * (N - 1) - 2 * (N - 2)) = 2 * N * (gd + gu) ∧
    gd * (2 + (N - 2)) + gu * (2 * (N - 1) - (N - 2)) = N * (gd + gu) ∧
    gd * (4 - 2) + gu * (0 + 2) = 2 * (gd + gu) := by sorry
