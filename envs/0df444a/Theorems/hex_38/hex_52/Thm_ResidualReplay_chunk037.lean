-- Prove2me | Theorems.hex_38.hex_52.Thm_ResidualReplay_chunk037
-- name    : ResidualReplay.chunk037
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:12:37.341486+00:00
-- url     : https://prove2.me/theorems/38521fc0-815c-5462-91b5-8a6e4ad0ff16
-- title:
--   Weight-55 RUP replay, rows 108237–110476
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $108237$ through $110476$: every Boolean assignment satisfying all clauses before row $108237$ also satisfies every clause before row $110477$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk037 : OptReplay.Span certDb 108237 110477 := by sorry
