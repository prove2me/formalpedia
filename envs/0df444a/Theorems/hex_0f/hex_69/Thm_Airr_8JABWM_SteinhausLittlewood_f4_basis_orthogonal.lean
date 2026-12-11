-- Prove2me | Theorems.hex_0f.hex_69.Thm_Airr_8JABWM_SteinhausLittlewood_f4_basis_orthogonal
-- name    : Airr_8JABWM.SteinhausLittlewood.f4_basis_orthogonal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:10:47.417119+00:00
-- url     : https://prove2.me/theorems/0f690796-5835-52a7-b012-1320dab49436
-- title:
--   F4 basis orthogonal (ARR-2026-2QJ14441Y18JABWM)
-- statement:
--   Formalized theorem `Airr_8JABWM.SteinhausLittlewood.f4_basis_orthogonal` from **Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geometry of U(n)** (`ARR-2026-2QJ14441Y18JABWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L335-L343

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.f4_basis_orthogonal :
    let v1 := [1, 1, 1, -1]
    let v2 := [1, -1, 1, 1]
    let v3 := [1, 1, -1, 1]
    let v4 := [1, -1, -1, -1]
    (dot4 v1 v1 = 4 ∧ dot4 v2 v2 = 4 ∧ dot4 v3 v3 = 4 ∧ dot4 v4 v4 = 4) ∧
    (dot4 v1 v2 = 0 ∧ dot4 v1 v3 = 0 ∧ dot4 v1 v4 = 0 ∧
     dot4 v2 v3 = 0 ∧ dot4 v2 v4 = 0 ∧ dot4 v3 v4 = 0) := by sorry
