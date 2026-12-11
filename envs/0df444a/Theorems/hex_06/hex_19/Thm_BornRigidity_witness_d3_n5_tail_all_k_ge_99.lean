-- Prove2me | Theorems.hex_06.hex_19.Thm_BornRigidity_witness_d3_n5_tail_all_k_ge_99
-- name    : BornRigidity.witness_d3_n5_tail_all_k_ge_99
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:32:29.8866+00:00
-- url     : https://prove2.me/theorems/0619f4c4-02c1-56de-b83b-2f5444e809a8
-- title:
--   Witness d3 n5 tail all k ge 99: Theorem 14: Non-asymptotic tail certificate for the d = 3, N = 5 witness F_{3,5}^*:
-- statement:
--   Theorem 14: Non-asymptotic tail certificate for the d = 3, N = 5 witness F_{3,5}^*:
--       for EVERY k >= 99, 9/5 - (666931953 / 75361000) / (k + 1) > 77/45.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.witness_d3_n5_tail_all_k_ge_99` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L418-L422

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.witness_d3_n5_tail_all_k_ge_99 (k : Nat) (hk : k >= 99) :
    4 * 75361000 * (k + 1) > 45 * 666931953 := by sorry
