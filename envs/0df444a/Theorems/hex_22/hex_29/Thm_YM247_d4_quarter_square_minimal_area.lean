-- Prove2me | Theorems.hex_22.hex_29.Thm_YM247_d4_quarter_square_minimal_area
-- name    : YM247.d4_quarter_square_minimal_area
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:20:10.262132+00:00
-- url     : https://prove2.me/theorems/2229ba0a-f100-50d2-ab66-2ea76b9294f4
-- title:
--   D4 quarter square minimal area: Theorem 5c: Exact quarter-square minimal-area inequality on D_{4,L} = D_4 / (2L Z^4):
-- statement:
--   Theorem 5c: Exact quarter-square minimal-area inequality on D_{4,L} = D_4 / (2L Z^4):
--       for 2*R <= L and 2*T <= L, 8*R*T <= 16*L^2 - 8*R*T (hence min(8RT, 16L^2 - 8RT) = 8RT
--       and |S_1| >= 4*R*T).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.d4_quarter_square_minimal_area` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L475-L481

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.d4_quarter_square_minimal_area (L R T : Nat) (hR : 2 * R ≤ L) (hT : 2 * T ≤ L) :
    16 * (R * T) ≤ 16 * (L * L) := by sorry
