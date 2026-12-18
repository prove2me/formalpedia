-- Prove2me | Theorems.hex_10.hex_1f.Thm_ResidualReplay_chunk106
-- name    : ResidualReplay.chunk106
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:55:08.164246+00:00
-- url     : https://prove2.me/theorems/101ffdad-a443-5dc8-8090-c5102bb6a60f
-- title:
--   Weight-55 RUP replay, rows 245837–248076
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $245837$ through $248076$: every Boolean assignment satisfying all clauses before row $245837$ also satisfies every clause before row $248077$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk106 : OptReplay.Span certDb 245837 248077 := by sorry
