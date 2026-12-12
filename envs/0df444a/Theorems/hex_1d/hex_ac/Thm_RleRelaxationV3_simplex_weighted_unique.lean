-- Prove2me | Theorems.hex_1d.hex_ac.Thm_RleRelaxationV3_simplex_weighted_unique
-- name    : RleRelaxationV3.simplex_weighted_unique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:55:47.207768+00:00
-- url     : https://prove2.me/theorems/1daca145-98c1-5f26-b648-1d544629304b
-- title:
--   Simplex weighted unique: Theorem 22 (Uniqueness of Optimal Non-Uniform Simplex Reweighting `p0 = 9/34, Lambda = 27/25`):
-- statement:
--   Theorem 22 (Uniqueness of Optimal Non-Uniform Simplex Reweighting `p0 = 9/34, Lambda = 27/25`):
--       For `p0 in [0, 1]` and `Lambda >= 27/25`, equality `max(p0, ((1-p0)/3)*Lambda) = 9/34`
--       holds iff `p0 = 9/34` and `Lambda = 27/25`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RleRelaxationV3.simplex_weighted_unique` from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L663-L702

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.simplex_weighted_unique (p0 Lam : Q)
    (hp0 : qLe qZero p0) (hp1 : qLe p0 qOne) (hLam : qLe ⟨27, 25, by decide⟩ Lam)
    (heq : qEq ⟨9, 34, by decide⟩ (qMax p0 (qMul (qMul ⟨1, 3, by decide⟩ (qSub qOne p0)) Lam))) :
    qEq p0 ⟨9, 34, by decide⟩ ∧ qEq Lam ⟨27, 25, by decide⟩ := by sorry
