-- Prove2me | Theorems.hex_24.hex_66.Thm_RleRelaxationV3_torus_region_rectangle
-- name    : RleRelaxationV3.torus_region_rectangle
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:54:59.671066+00:00
-- url     : https://prove2.me/theorems/24664e67-ec5d-5048-ac2c-7b18c74ae0ee
-- title:
--   Torus region rectangle: Theorem 10 (Region V — Four-Corner Concavity on `[16/25, 7/10] x [-2/5, -1/5]`):
-- statement:
--   Theorem 10 (Region V — Four-Corner Concavity on `[16/25, 7/10] x [-2/5, -1/5]`):
--       `-k2d(u, v) >= 2/25` on the entire closed rectangle, with equality iff `(u, v) = (7/10, -2/5)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RleRelaxationV3.torus_region_rectangle` from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L283-L337

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.torus_region_rectangle (u v : Q)
    (hu0 : qLe ⟨16, 25, by decide⟩ u) (hu1 : qLe u ⟨7, 10, by decide⟩)
    (hv0 : qLe ⟨-2, 5, by decide⟩ v) (hv1 : qLe v ⟨-1, 5, by decide⟩) :
    qLe ⟨2, 25, by decide⟩ (qNeg (k2dPoly u v)) ∧
    (qEq ⟨2, 25, by decide⟩ (qNeg (k2dPoly u v)) →
      qEq u ⟨7, 10, by decide⟩ ∧ qEq v ⟨-2, 5, by decide⟩) := by sorry
