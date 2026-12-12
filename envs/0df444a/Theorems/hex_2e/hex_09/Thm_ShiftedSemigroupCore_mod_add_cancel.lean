-- Prove2me | Theorems.hex_2e.hex_09.Thm_ShiftedSemigroupCore_mod_add_cancel
-- name    : ShiftedSemigroupCore.mod_add_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:09:57.165609+00:00
-- url     : https://prove2.me/theorems/2e09fbe1-66d9-5dd2-980b-0ec0a0604fc0
-- title:
--   Mod add cancel: Helper: `(a + b) % c = a % c` implies `b % c = 0` when `c > 0`
-- statement:
--   Helper: `(a + b) % c = a % c` implies `b % c = 0` when `c > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.mod_add_cancel` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L327-L354

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.mod_add_cancel {a b c : Nat} (hc : 0 < c) (h : (a + b) % c = a % c) :
    b % c = 0 := by sorry
