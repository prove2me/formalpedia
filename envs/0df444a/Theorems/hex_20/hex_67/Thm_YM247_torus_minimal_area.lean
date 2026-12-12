-- Prove2me | Theorems.hex_20.hex_67.Thm_YM247_torus_minimal_area
-- name    : YM247.torus_minimal_area
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:19:05.354475+00:00
-- url     : https://prove2.me/theorems/2067432f-c578-55a9-a76e-25a7f65e5b08
-- title:
--   Torus minimal area: Theorem 4a: On a torus of side L >= 2, any rectangle R x T with 1 <= R, T <= L/2
-- statement:
--   Theorem 4a: On a torus of side L >= 2, any rectangle R x T with 1 <= R, T <= L/2
--       satisfies 2 * (R * T) <= L^2, so min(R*T, L^2 - R*T) = R * T.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.torus_minimal_area` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L339-L350

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.torus_minimal_area (L R T : Nat) (hR : 2 * R ≤ L) (hT : 2 * T ≤ L) :
    2 * (R * T) ≤ L * L := by sorry
