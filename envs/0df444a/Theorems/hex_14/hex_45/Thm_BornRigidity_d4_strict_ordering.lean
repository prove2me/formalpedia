-- Prove2me | Theorems.hex_14.hex_45.Thm_BornRigidity_d4_strict_ordering
-- name    : BornRigidity.d4_strict_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:31:37.91275+00:00
-- url     : https://prove2.me/theorems/14453a15-bccf-5db7-9472-cfe444f070ff
-- title:
--   D4 strict ordering: Theorem 7: Strict ordering in d = 4:
-- statement:
--   Theorem 7: Strict ordering in d = 4:
--       ceiling(N >= 6) = 8/3 < gamma^{ONB}(4) = 14/5 < g_6^{simp}(4) = 22018975/7340032 < 16/5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.d4_strict_ordering` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L321-L327

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.d4_strict_ordering :
    8 * 5 < 14 * 3 ∧
    14 * 7340032 < 22018975 * 5 ∧
    22018975 * 5 < 16 * 7340032 := by sorry
