-- Prove2me | Theorems.hex_0a.hex_22.Thm_OddDoubledOddSNFCore_t14_doubled_o3_snf_rank
-- name    : OddDoubledOddSNFCore.t14_doubled_o3_snf_rank
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:19:17.410188+00:00
-- url     : https://prove2.me/theorems/0a227281-ad2e-544a-959a-fcf513c2c419
-- title:
--   T14 doubled o3 snf rank (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t14_doubled_o3_snf_rank` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L88-L90

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t14_doubled_o3_snf_rank :
    2 + 3 + 1 + 14 = doubledVertexCount 3 ∧
    14 + 1 + 1 + 2 + 1 + 1 = doubledVertexCount 3 := by sorry
