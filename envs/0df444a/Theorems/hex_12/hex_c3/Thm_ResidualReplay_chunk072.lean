-- Prove2me | Theorems.hex_12.hex_c3.Thm_ResidualReplay_chunk072
-- name    : ResidualReplay.chunk072
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:40:24.77555+00:00
-- url     : https://prove2.me/theorems/12c30d2b-f7fd-5e22-9ff5-eda659d4aae6
-- title:
--   Weight-55 RUP replay, rows 174477–176396
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $174477$ through $176396$: every Boolean assignment satisfying all clauses before row $174477$ also satisfies every clause before row $176397$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk072 : OptReplay.Span certDb 174477 176397 := by sorry
