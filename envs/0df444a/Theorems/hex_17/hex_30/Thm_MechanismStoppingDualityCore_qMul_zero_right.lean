-- Prove2me | Theorems.hex_17.hex_30.Thm_MechanismStoppingDualityCore_qMul_zero_right
-- name    : MechanismStoppingDualityCore.qMul_zero_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:01:49.144637+00:00
-- url     : https://prove2.me/theorems/1730fada-c958-5116-b8a1-0747ce1c6979
-- title:
--   Q Mul zero right (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qMul_zero_right` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L243-L244

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qMul_zero_right (a : RatQ) : qEq (qMul a qZero) qZero := by sorry
