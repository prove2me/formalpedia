-- Prove2me | Theorems.hex_12.hex_fe.Thm_AirrF41BiluLinialAllDegree_am_hm_strict_nat
-- name    : AirrF41BiluLinialAllDegree.am_hm_strict_nat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:13:33.583539+00:00
-- url     : https://prove2.me/theorems/12fef1a6-1883-547e-9fd3-ee218ddab53e
-- title:
--   Am hm strict nat: Strict AM-HM inequality over `Nat`: if `a != b`, then `4 * (a * b) < (a + b)^2`
-- statement:
--   Strict AM-HM inequality over `Nat`: if `a != b`, then `4 * (a * b) < (a + b)^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF41BiluLinialAllDegree.am_hm_strict_nat` from `src/lean/BiluLinialAllDegreeCore.lean` (`ARR-2026-70Q0CR79D69E28MD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Disproof of the Bilu-Linial Signing Conjecture for Every Degree d >= 3 and Arbitrary Girth g >= 3 via Exact Odd-Cycle Green Functions and AM-HM Parabo", AIRR.SCIENCE record ARR-2026-70Q0CR79D69E28MD, https://airr.science/papers/ARR-2026-70Q0CR79D69E28MD/ (DOI: 10.5281/zenodo.24731598) — src/lean/BiluLinialAllDegreeCore.lean#L105-L134

import Definitions.hex_dc.hex_a0.Def_BiluLinialAllDegreeCore_9E28MD

open AirrF41BiluLinialAllDegree

theorem AirrF41BiluLinialAllDegree.am_hm_strict_nat (a b : Nat) (hne : a ≠ b) :
    4 * (a * b) < (a + b) * (a + b) := by sorry
