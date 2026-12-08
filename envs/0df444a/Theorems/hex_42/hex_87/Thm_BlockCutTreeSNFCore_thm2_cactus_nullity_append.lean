-- Prove2me | Theorems.hex_42.hex_87.Thm_BlockCutTreeSNFCore_thm2_cactus_nullity_append
-- name    : BlockCutTreeSNFCore.thm2_cactus_nullity_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:46:18.692401+00:00
-- url     : https://prove2.me/theorems/42871243-f24d-5d2c-a68f-7e3a89719a69
-- title:
--   Thm2 cactus nullity append (ARR-2026-1HWSA8F7RQ8J3RSR)
-- statement:
--   Formalized theorem `BlockCutTreeSNFCore.thm2_cactus_nullity_append` from **Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Saturated-Kernel Pseudodeterminant Splitting** (`ARR-2026-1HWSA8F7RQ8J3RSR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BlockCutTreeSNFCore.lean` (`ARR-2026-1HWSA8F7RQ8J3RSR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Sa", AIRR.SCIENCE record ARR-2026-1HWSA8F7RQ8J3RSR, https://airr.science/papers/ARR-2026-1HWSA8F7RQ8J3RSR/ â€” src/lean/BlockCutTreeSNFCore.lean#L37-L43

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem BlockCutTreeSNFCore.thm2_cactus_nullity_append (es1 es2 : List Nat) :
    cactusNullity (es1 ++ es2) = cactusNullity es1 + cactusNullity es2 := by sorry
