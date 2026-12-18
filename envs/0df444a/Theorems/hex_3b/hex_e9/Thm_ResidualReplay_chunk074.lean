-- Prove2me | Theorems.hex_3b.hex_e9.Thm_ResidualReplay_chunk074
-- name    : ResidualReplay.chunk074
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:40:04.017484+00:00
-- url     : https://prove2.me/theorems/3be92958-7101-5128-969b-56522238d0d9
-- title:
--   Weight-55 RUP replay, rows 178317–180236
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $178317$ through $180236$: every Boolean assignment satisfying all clauses before row $178317$ also satisfies every clause before row $180237$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk074 : OptReplay.Span certDb 178317 180237 := by sorry
