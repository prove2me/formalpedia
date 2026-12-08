-- Prove2me | Theorems.hex_3a.hex_c7.Thm_BlockCutTreeSNFCore_thm3_two_cycle_strict_inequality
-- name    : BlockCutTreeSNFCore.thm3_two_cycle_strict_inequality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:47:09.418988+00:00
-- url     : https://prove2.me/theorems/3ac7d6f8-09db-59ab-9a99-eb4b586f1871
-- title:
--   Thm3 two cycle strict inequality (ARR-2026-1HWSA8F7RQ8J3RSR)
-- statement:
--   Formalized theorem `BlockCutTreeSNFCore.thm3_two_cycle_strict_inequality` from **Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Saturated-Kernel Pseudodeterminant Splitting** (`ARR-2026-1HWSA8F7RQ8J3RSR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BlockCutTreeSNFCore.lean` (`ARR-2026-1HWSA8F7RQ8J3RSR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Sa", AIRR.SCIENCE record ARR-2026-1HWSA8F7RQ8J3RSR, https://airr.science/papers/ARR-2026-1HWSA8F7RQ8J3RSR/ â€” src/lean/BlockCutTreeSNFCore.lean#L62-L66

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem BlockCutTreeSNFCore.thm3_two_cycle_strict_inequality (a b : Nat) (ha : 2 <= a) (hb : 2 <= b) :
    3 * (a * b) + a + b - 1 < 4 * (a * b) := by sorry
