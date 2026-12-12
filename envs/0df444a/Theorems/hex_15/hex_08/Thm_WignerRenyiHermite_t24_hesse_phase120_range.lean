-- Prove2me | Theorems.hex_15.hex_08.Thm_WignerRenyiHermite_t24_hesse_phase120_range
-- name    : WignerRenyiHermite.t24_hesse_phase120_range
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:21:08.042845+00:00
-- url     : https://prove2.me/theorems/15088233-a57d-5dd1-8e19-7b338d8e026e
-- title:
--   T24 hesse phase120 range (ARR-2026-2B2QJ72AK18NBVZC)
-- statement:
--   Formalized theorem `WignerRenyiHermite.t24_hesse_phase120_range` from **Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse** (`ARR-2026-2B2QJ72AK18NBVZC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/WignerRenyiHermiteHouseholder.lean` (`ARR-2026-2B2QJ72AK18NBVZC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse", AIRR.SCIENCE record ARR-2026-2B2QJ72AK18NBVZC, https://airr.science/papers/ARR-2026-2B2QJ72AK18NBVZC/ — src/WignerRenyiHermiteHouseholder.lean#L693-L701

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem WignerRenyiHermite.t24_hesse_phase120_range (c : Int) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    16 ≤ 19 + 3 * c ∧ 19 + 3 * c ≤ 22 := by sorry
