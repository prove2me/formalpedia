-- Prove2me | Theorems.hex_2f.hex_83.Thm_MechanismStoppingDualityCore_qNeg_congr
-- name    : MechanismStoppingDualityCore.qNeg_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:02:29.81815+00:00
-- url     : https://prove2.me/theorems/2f83ad1d-6082-5004-8df4-0ea1133c2774
-- title:
--   Q Neg congr (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qNeg_congr` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L265-L266

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qNeg_congr {a a' : RatQ} (ha : qEq a a') : qEq (qNeg a) (qNeg a') := by sorry
