-- Prove2me | Theorems.hex_36.hex_60.Thm_MechanismStoppingDualityCore_qSumFin_mul_left
-- name    : MechanismStoppingDualityCore.qSumFin_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:03:11.341869+00:00
-- url     : https://prove2.me/theorems/366031b9-273d-5066-996a-e710537c5e73
-- title:
--   Q Sum Fin mul left (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qSumFin_mul_left` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L432-L438

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qSumFin_mul_left (c : RatQ) (f : Nat → RatQ) (n : Nat) :
    qEq (qSumFin (fun k => qMul c (f k)) n) (qMul c (qSumFin f n)) := by sorry
