-- Prove2me | Theorems.hex_18.hex_aa.Thm_ShiftedSemigroupCore_pigeonhole_nat
-- name    : ShiftedSemigroupCore.pigeonhole_nat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:08:42.541945+00:00
-- url     : https://prove2.me/theorems/18aa2c9d-53d2-5f9e-8fa2-d5702b48bc4d
-- title:
--   Pigeonhole nat: Elementary Pigeonhole Principle on `Nat → Nat` mapped into `{0, ..., m - 1}`:
-- statement:
--   Elementary Pigeonhole Principle on `Nat → Nat` mapped into `{0, ..., m - 1}`:
--       among `m + 1` indices `{0, ..., m}`, two distinct indices collide.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.pigeonhole_nat` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L246-L290

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.pigeonhole_nat : ∀ (m : Nat) (f : Nat → Nat),
    (∀ i, i ≤ m → f i < m) → ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by sorry
