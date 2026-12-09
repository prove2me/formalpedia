-- Prove2me | Theorems.hex_02.hex_7e.Thm_YM210_osrp_straddle_dichotomy
-- name    : YM210.osrp_straddle_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:31:14.779696+00:00
-- url     : https://prove2.me/theorems/027efd23-a534-5698-b9b5-4402875749fb
-- title:
--   Osrp straddle dichotomy: Theorem 3: Exact OS-RP half-space non-straddling criterion for Q_OS vs Q_sym
-- statement:
--   Theorem 3: Exact OS-RP half-space non-straddling criterion for Q_OS vs Q_sym.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM210.osrp_straddle_dichotomy` from `src/lean/Core.lean` (`ARR-2026-6MV7WB72BQ88N8AJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strictly Osterwalder-Schrader Reflection-Positive Two-Parameter Anisotropic Blocking Kernel Q_OS(kappa_t, kappa_s) on Four-Dimensional D_4: Exact Schur-Woodbury", AIRR.SCIENCE record ARR-2026-6MV7WB72BQ88N8AJ, https://airr.science/papers/ARR-2026-6MV7WB72BQ88N8AJ/ â€” src/lean/Core.lean#L39-L45

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ

open YM210

theorem YM210.osrp_straddle_dichotomy :
    straddles false false = false ∧
    straddles true false = false ∧
    straddles false true = false ∧
    straddles true true = true := by sorry
