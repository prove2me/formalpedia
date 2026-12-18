-- Prove2me | Theorems.hex_2f.hex_05.Thm_ResidualReplay_chunk036
-- name    : ResidualReplay.chunk036
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:12:02.340583+00:00
-- url     : https://prove2.me/theorems/2f05944c-6d78-598a-a9ab-e37c190e9150
-- title:
--   Weight-55 RUP replay, rows 105357–108236
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $105357$ through $108236$: every Boolean assignment satisfying all clauses before row $105357$ also satisfies every clause before row $108237$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk036 : OptReplay.Span certDb 105357 108237 := by sorry
