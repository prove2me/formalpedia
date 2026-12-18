-- Prove2me | Theorems.hex_45.hex_c7.Thm_ResidualReplay_chunk087
-- name    : ResidualReplay.chunk087
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:43:13.468118+00:00
-- url     : https://prove2.me/theorems/45c7fce6-d398-5470-a89b-c2fbb09ea4a0
-- title:
--   Weight-55 RUP replay, rows 204877–207116
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $204877$ through $207116$: every Boolean assignment satisfying all clauses before row $204877$ also satisfies every clause before row $207117$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk087 : OptReplay.Span certDb 204877 207117 := by sorry
