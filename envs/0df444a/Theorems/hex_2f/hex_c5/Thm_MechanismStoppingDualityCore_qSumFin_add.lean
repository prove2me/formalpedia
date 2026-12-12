-- Prove2me | Theorems.hex_2f.hex_c5.Thm_MechanismStoppingDualityCore_qSumFin_add
-- name    : MechanismStoppingDualityCore.qSumFin_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:03:05.290617+00:00
-- url     : https://prove2.me/theorems/2fc53098-729a-5dc9-ad10-5ed2817a4ae8
-- title:
--   Q Sum Fin add (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qSumFin_add` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L412-L420

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qSumFin_add (f g : Nat → RatQ) (n : Nat) :
    qEq (qSumFin (fun k => qAdd (f k) (g k)) n) (qAdd (qSumFin f n) (qSumFin g n)) := by sorry
