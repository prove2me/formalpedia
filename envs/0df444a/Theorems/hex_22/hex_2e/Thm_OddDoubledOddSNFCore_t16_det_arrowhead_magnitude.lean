-- Prove2me | Theorems.hex_22.hex_2e.Thm_OddDoubledOddSNFCore_t16_det_arrowhead_magnitude
-- name    : OddDoubledOddSNFCore.t16_det_arrowhead_magnitude
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:19:29.116497+00:00
-- url     : https://prove2.me/theorems/222e85ae-3550-53ec-9402-53740944d90c
-- title:
--   T16 det arrowhead magnitude (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t16_det_arrowhead_magnitude` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L96-L102

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t16_det_arrowhead_magnitude (k : Nat) (hk : 2 ≤ k) :
    (2 ^ (2 * k - 3)) * topInvarD2O k = (2 ^ (2 * k - 2)) * (2 * k - 1) := by sorry
