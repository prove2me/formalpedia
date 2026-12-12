-- Prove2me | Theorems.hex_3b.hex_7e.Thm_ShiftedSemigroupCore_take_split_mid
-- name    : ShiftedSemigroupCore.take_split_mid
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:09:39.825134+00:00
-- url     : https://prove2.me/theorems/3b7eea65-03a9-5bc5-a75a-69329cb0e7b2
-- title:
--   Take split mid: Helper: `take j xs = take i xs ++ take (j - i) (drop i xs)` when `i ≤ j ≤ xs.length`
-- statement:
--   Helper: `take j xs = take i xs ++ take (j - i) (drop i xs)` when `i ≤ j ≤ xs.length`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.take_split_mid` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L315-L325

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.take_split_mid (xs : List Nat) (i j : Nat) (hij : i ≤ j) (hjl : j ≤ xs.length) :
    xs.take j = xs.take i ++ (xs.drop i).take (j - i) := by sorry
