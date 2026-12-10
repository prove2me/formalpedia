-- Prove2me | Theorems.hex_2d.hex_73.Thm_OddDoubledOddSNFCore_t08_exponent_sum_identity
-- name    : OddDoubledOddSNFCore.t08_exponent_sum_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:18:33.979871+00:00
-- url     : https://prove2.me/theorems/2d73f5a1-583d-5b81-b006-56236cdc13b0
-- title:
--   T08 exponent sum identity (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t08_exponent_sum_identity` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L58-L61

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t08_exponent_sum_identity (k : Nat) (hk : 2 ≤ k) :
    unitExpD2O k + twoExpD2O k + topExpD2O k = rankD2O k := by sorry
