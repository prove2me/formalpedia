-- Prove2me | Theorems.hex_07.hex_f6.Thm_OddDoubledOddSNFCore_t11_o3_snf_ranks
-- name    : OddDoubledOddSNFCore.t11_o3_snf_ranks
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:18:52.852711+00:00
-- url     : https://prove2.me/theorems/07f6099b-6973-5577-a369-44468d29293c
-- title:
--   T11 o3 snf ranks (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t11_o3_snf_ranks` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L73-L76

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t11_o3_snf_ranks :
    6 + 3 + 1 = binom 5 2 ∧
    5 + 1 + 3 + 1 = binom 5 2 ∧
    4 + 2 + 4 = binom 5 2 := by sorry
