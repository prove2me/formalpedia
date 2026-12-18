-- Prove2me | Theorems.hex_21.hex_72.Thm_ResidualReplay_chunk102
-- name    : ResidualReplay.chunk102
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:54:16.08227+00:00
-- url     : https://prove2.me/theorems/21727097-3705-5b73-bf7c-0c625c50ca38
-- title:
--   Weight-55 RUP replay, rows 237517–239436
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $237517$ through $239436$: every Boolean assignment satisfying all clauses before row $237517$ also satisfies every clause before row $239437$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk102 : OptReplay.Span certDb 237517 239437 := by sorry
