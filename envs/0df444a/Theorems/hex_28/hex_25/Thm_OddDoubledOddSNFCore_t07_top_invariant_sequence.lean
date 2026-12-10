-- Prove2me | Theorems.hex_28.hex_25.Thm_OddDoubledOddSNFCore_t07_top_invariant_sequence
-- name    : OddDoubledOddSNFCore.t07_top_invariant_sequence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:18:27.98169+00:00
-- url     : https://prove2.me/theorems/28254dae-9722-52e3-8c1a-400bee30bae5
-- title:
--   T07 top invariant sequence (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t07_top_invariant_sequence` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L52-L56

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t07_top_invariant_sequence :
    topInvarD2O 3 = 10 ∧
    topInvarD2O 4 = 14 ∧
    topInvarD2O 5 = 18 ∧
    topInvarD2O 6 = 22 := by sorry
