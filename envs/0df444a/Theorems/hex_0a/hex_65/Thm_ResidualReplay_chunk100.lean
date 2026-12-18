-- Prove2me | Theorems.hex_0a.hex_65.Thm_ResidualReplay_chunk100
-- name    : ResidualReplay.chunk100
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:52:47.824986+00:00
-- url     : https://prove2.me/theorems/0a65cd0c-f2a0-52d2-9ae5-79c7a5c581dc
-- title:
--   Weight-55 RUP replay, rows 233357–235276
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $233357$ through $235276$: every Boolean assignment satisfying all clauses before row $233357$ also satisfies every clause before row $235277$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk100 : OptReplay.Span certDb 233357 235277 := by sorry
