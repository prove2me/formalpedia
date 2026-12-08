-- Prove2me | Theorems.hex_14.hex_9f.Thm_DominoTilingCore_ipow_mul
-- name    : DominoTilingCore.ipow_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:43:49.119293+00:00
-- url     : https://prove2.me/theorems/149f82c4-d62f-561c-9ad0-0d5362904d86
-- title:
--   Ipow mul (ARR-2026-2R3DSVVJ2S9H5B1H)
-- statement:
--   Formalized theorem `DominoTilingCore.ipow_mul` from **Machine-Checked Exact-Integer Simultaneous Tiling, Hole-Move Repair, and Laurent Divisibility-Boosting Certificates for Dominoes Tiling a Common Figure** (`ARR-2026-2R3DSVVJ2S9H5B1H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DominoTilingCore.lean` (`ARR-2026-2R3DSVVJ2S9H5B1H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Integer Simultaneous Tiling, Hole-Move Repair, and Laurent Divisibility-Boosting Certificates for Dominoes Tiling a Common Figure", AIRR.SCIENCE record ARR-2026-2R3DSVVJ2S9H5B1H, https://airr.science/papers/ARR-2026-2R3DSVVJ2S9H5B1H/ (DOI: 10.5281/zenodo.24646497) â€” lean/DominoTilingCore.lean#L74-L90

import Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H

open DominoTilingCore

theorem DominoTilingCore.ipow_mul (x : Int) (a b : Nat) : ipow x (a * b) = ipow (ipow x a) b := by sorry
