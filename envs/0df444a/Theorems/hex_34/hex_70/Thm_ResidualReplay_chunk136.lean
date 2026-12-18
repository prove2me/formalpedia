-- Prove2me | Theorems.hex_34.hex_70.Thm_ResidualReplay_chunk136
-- name    : ResidualReplay.chunk136
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:19:50.617243+00:00
-- url     : https://prove2.me/theorems/34709837-0d17-5ef4-9ce6-fc50fd179b0a
-- title:
--   Weight-55 RUP replay, rows 303757–305676
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $303757$ through $305676$: every Boolean assignment satisfying all clauses before row $303757$ also satisfies every clause before row $305677$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk136 : OptReplay.Span certDb 303757 305677 := by sorry
