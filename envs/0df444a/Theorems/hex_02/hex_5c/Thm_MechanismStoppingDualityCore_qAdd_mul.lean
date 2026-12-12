-- Prove2me | Theorems.hex_02.hex_5c.Thm_MechanismStoppingDualityCore_qAdd_mul
-- name    : MechanismStoppingDualityCore.qAdd_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:02:17.462907+00:00
-- url     : https://prove2.me/theorems/025c0f0a-5cf4-555a-be99-fa8300c9d303
-- title:
--   Q Add mul (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qAdd_mul` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L252-L253

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qAdd_mul (a b c : RatQ) : qEq (qMul (qAdd a b) c) (qAdd (qMul a c) (qMul b c)) := by sorry
