-- Prove2me | Theorems.hex_37.hex_05.Thm_Airr_8JABWM_SteinhausLittlewood_GInt_normSq_nonneg
-- name    : Airr_8JABWM.SteinhausLittlewood.GInt.normSq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:11:17.563841+00:00
-- url     : https://prove2.me/theorems/370564b1-4795-5a96-950b-11a89d9e5db6
-- title:
--   Norm Sq nonneg (ARR-2026-2QJ14441Y18JABWM)
-- statement:
--   Formalized theorem `Airr_8JABWM.SteinhausLittlewood.GInt.normSq_nonneg` from **Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geometry of U(n)** (`ARR-2026-2QJ14441Y18JABWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L63-L67

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.GInt.normSq_nonneg (a : GInt) : 0 ≤ a.normSq := by sorry
