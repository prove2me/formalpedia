-- Prove2me | Theorems.hex_25.hex_70.Thm_OddDoubledOddSNFCore_t09_top_invariant_linear
-- name    : OddDoubledOddSNFCore.t09_top_invariant_linear
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:18:40.69907+00:00
-- url     : https://prove2.me/theorems/257066c5-1c7c-5301-b578-8ef4ec9a512a
-- title:
--   T09 top invariant linear (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t09_top_invariant_linear` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L63-L66

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t09_top_invariant_linear (k : Nat) (hk : 1 ≤ k) :
    topInvarD2O k = 4 * k - 2 := by sorry
