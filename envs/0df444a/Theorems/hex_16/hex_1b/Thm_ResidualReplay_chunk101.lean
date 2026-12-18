-- Prove2me | Theorems.hex_16.hex_1b.Thm_ResidualReplay_chunk101
-- name    : ResidualReplay.chunk101
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:52:37.753888+00:00
-- url     : https://prove2.me/theorems/161b8f6f-f959-5f6e-881a-9a7ec222436a
-- title:
--   Weight-55 RUP replay, rows 235277–237516
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $235277$ through $237516$: every Boolean assignment satisfying all clauses before row $235277$ also satisfies every clause before row $237517$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk101 : OptReplay.Span certDb 235277 237517 := by sorry
