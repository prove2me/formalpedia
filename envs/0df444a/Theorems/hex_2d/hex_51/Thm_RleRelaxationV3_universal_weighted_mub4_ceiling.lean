-- Prove2me | Theorems.hex_2d.hex_51.Thm_RleRelaxationV3_universal_weighted_mub4_ceiling
-- name    : RleRelaxationV3.universal_weighted_mub4_ceiling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:55:35.682031+00:00
-- url     : https://prove2.me/theorems/2d517287-fd4a-5feb-a37a-2ae42bb85d5e
-- title:
--   Universal weighted mub4 ceiling: Theorem 15 (Universal Weighted Four-Basis MUB-4 Ceiling `3/4`):
-- statement:
--   Theorem 15 (Universal Weighted Four-Basis MUB-4 Ceiling `3/4`):
--       For any probability weights `p0 + p1 + p2 + p3 = 1`, `max(p0, p1, p2, p3) >= 1/4`,
--       so `gamma <= 3/4`, with equality only at uniform `p0 = p1 = p2 = p3 = 1/4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RleRelaxationV3.universal_weighted_mub4_ceiling` from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L443-L522

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.universal_weighted_mub4_ceiling (p0 p1 p2 p3 : Q)
    (hsum : qEq (qAdd (qAdd p0 p1) (qAdd p2 p3)) qOne) :
    let m := qMax (qMax p0 p1) (qMax p2 p3)
    qLe ⟨1, 4, by decide⟩ m ∧
    (qEq ⟨1, 4, by decide⟩ m →
      qEq p0 ⟨1, 4, by decide⟩ ∧ qEq p1 ⟨1, 4, by decide⟩ ∧
      qEq p2 ⟨1, 4, by decide⟩ ∧ qEq p3 ⟨1, 4, by decide⟩) := by sorry
