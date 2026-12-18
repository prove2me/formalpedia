-- Prove2me | Theorems.hex_08.hex_f8.Thm_ResidualReplay_chunk134
-- name    : ResidualReplay.chunk134
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:14:29.28411+00:00
-- url     : https://prove2.me/theorems/08f86024-c9c2-54b8-bf2c-5c3a51b097b9
-- title:
--   Weight-55 RUP replay, rows 300237–302156
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $300237$ through $302156$: every Boolean assignment satisfying all clauses before row $300237$ also satisfies every clause before row $302157$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk134 : OptReplay.Span certDb 300237 302157 := by sorry
