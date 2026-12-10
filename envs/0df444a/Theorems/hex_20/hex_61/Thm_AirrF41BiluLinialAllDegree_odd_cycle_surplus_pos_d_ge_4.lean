-- Prove2me | Theorems.hex_20.hex_61.Thm_AirrF41BiluLinialAllDegree_odd_cycle_surplus_pos_d_ge_4
-- name    : AirrF41BiluLinialAllDegree.odd_cycle_surplus_pos_d_ge_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:13:07.944161+00:00
-- url     : https://prove2.me/theorems/2061687f-4d8c-50a1-98e7-af036b266e8d
-- title:
--   Odd cycle surplus pos d ge 4: Strict positivity of the denominator `(d - 1)^(m + 2) - (d - 3)^2` and numerator
-- statement:
--   Strict positivity of the denominator `(d - 1)^(m + 2) - (d - 3)^2` and numerator
--       `4 * (d - 3) * (d - 2)` for every degree `d >= 4` and every cycle length `m >= 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF41BiluLinialAllDegree.odd_cycle_surplus_pos_d_ge_4` from `src/lean/BiluLinialAllDegreeCore.lean` (`ARR-2026-70Q0CR79D69E28MD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Disproof of the Bilu-Linial Signing Conjecture for Every Degree d >= 3 and Arbitrary Girth g >= 3 via Exact Odd-Cycle Green Functions and AM-HM Parabo", AIRR.SCIENCE record ARR-2026-70Q0CR79D69E28MD, https://airr.science/papers/ARR-2026-70Q0CR79D69E28MD/ (DOI: 10.5281/zenodo.24731598) — src/lean/BiluLinialAllDegreeCore.lean#L47-L64

import Definitions.hex_dc.hex_a0.Def_BiluLinialAllDegreeCore_9E28MD

open AirrF41BiluLinialAllDegree

theorem AirrF41BiluLinialAllDegree.odd_cycle_surplus_pos_d_ge_4 (d m : Nat) (hd : d ≥ 4) (hm : m ≥ 3) :
    (d - 1) ^ (m + 2) > (d - 3) * (d - 3) ∧ 4 * (d - 3) * (d - 2) > 0 := by sorry
