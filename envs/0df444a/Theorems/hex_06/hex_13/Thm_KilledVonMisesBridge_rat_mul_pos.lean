-- Prove2me | Theorems.hex_06.hex_13.Thm_KilledVonMisesBridge_rat_mul_pos
-- name    : KilledVonMisesBridge.rat_mul_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:02:12.753937+00:00
-- url     : https://prove2.me/theorems/0613bcd0-b0b1-5a0f-a022-c948a493b20b
-- title:
--   Rat mul pos: Helper: strict positivity of product of two strictly positive rationals
-- statement:
--   Helper: strict positivity of product of two strictly positive rationals.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KilledVonMisesBridge.rat_mul_pos` from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L39-L49

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by sorry
