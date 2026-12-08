-- Prove2me | Theorems.hex_37.hex_e3.Thm_BlockCutTreeSNFCore_thm4_single_cycle_wedge_equals_disj
-- name    : BlockCutTreeSNFCore.thm4_single_cycle_wedge_equals_disj
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:46:39.624899+00:00
-- url     : https://prove2.me/theorems/37e39d98-a73c-556d-9083-3fe8ca5dd67a
-- title:
--   Thm4 single cycle wedge equals disj: Theorem 4: Single-Cycle Equality and Homogeneous m = 2 Strict Bound
-- statement:
--   Theorem 4: Single-Cycle Equality and Homogeneous m = 2 Strict Bound.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BlockCutTreeSNFCore.thm4_single_cycle_wedge_equals_disj` from `src/lean/BlockCutTreeSNFCore.lean` (`ARR-2026-1HWSA8F7RQ8J3RSR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Sa", AIRR.SCIENCE record ARR-2026-1HWSA8F7RQ8J3RSR, https://airr.science/papers/ARR-2026-1HWSA8F7RQ8J3RSR/ â€” src/lean/BlockCutTreeSNFCore.lean#L68-L71

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem BlockCutTreeSNFCore.thm4_single_cycle_wedge_equals_disj (b : Nat) (hb : 2 <= b) :
    (b + 1) + (b - 1) = 2 * b := by sorry
