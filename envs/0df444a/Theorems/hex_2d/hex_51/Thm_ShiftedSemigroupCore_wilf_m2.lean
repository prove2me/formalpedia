-- Prove2me | Theorems.hex_2d.hex_51.Thm_ShiftedSemigroupCore_wilf_m2
-- name    : ShiftedSemigroupCore.wilf_m2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:51:48.944006+00:00
-- url     : https://prove2.me/theorems/2d514270-bda0-5467-b534-0bcde5276793
-- title:
--   Wilf m2: Helper: exact `m = 2` Wilf polynomial positivity for all `d ≥ 3`
-- statement:
--   Helper: exact `m = 2` Wilf polynomial positivity for all `d ≥ 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.wilf_m2` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L813-L875

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.wilf_m2 (d : Nat) (hd : 3 ≤ d) :
    3 * d ^ 4 ≤ 4 * (3 * (d - 1) * d ^ 2 + (d - 1) ^ 4) := by sorry
