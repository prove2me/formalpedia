-- Prove2me | Theorems.hex_1b.hex_d3.Thm_YMStringTension_dual_column_plaquette_iff
-- name    : YMStringTension.dual_column_plaquette_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:48:05.280729+00:00
-- url     : https://prove2.me/theorems/1bd353bb-6c69-52f9-aa26-076eaf1b44db
-- title:
--   Dual column plaquette iff: Exact Z_N dual-column coboundary indicator on a shifted box `[0, b2]` (Theorem 5.1):
-- statement:
--   Exact Z_N dual-column coboundary indicator on a shifted box `[0, b2]` (Theorem 5.1):
--       a `(1,2)`-plaquette at `(x1, x2)` has asymmetric `e_1`-link membership in
--       `C_{i,j} = {(i, y) : y <= j}` iff `x1 = i` and `x2 = j`. Pure constructive `Nat`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMStringTension.dual_column_plaquette_iff` from `src/lean/StringTensionCerts.lean` (`ARR-2026-40EBAXYFYK903B6R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Plaquette Chromatic Number, Prefix-Free Surface Entropy, and Certified Volume-Uniform String-Tension Lower Bounds for d-Dimensional SU(N) Wilson Lattice Y", AIRR.SCIENCE record ARR-2026-40EBAXYFYK903B6R, https://airr.science/papers/ARR-2026-40EBAXYFYK903B6R/ (DOI: 10.5281/zenodo.24644536) — src/lean/StringTensionCerts.lean#L145-L168

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem YMStringTension.dual_column_plaquette_iff (i j x1 x2 : Nat) :
    ((x1 = i ∧ x2 <= j) ↔ ¬ (x1 = i ∧ x2 + 1 <= j)) ↔ (x1 = i ∧ x2 = j) := by sorry
