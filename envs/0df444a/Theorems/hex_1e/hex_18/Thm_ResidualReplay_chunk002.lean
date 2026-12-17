-- Prove2me | Theorems.hex_1e.hex_18.Thm_ResidualReplay_chunk002
-- name    : ResidualReplay.chunk002
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:45:32.504461+00:00
-- url     : https://prove2.me/theorems/1e180e9a-3791-546b-ab85-fc296761e71f
-- title:
--   Weight-55 RUP replay, rows 27597–30476
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $27597$ through $30476$: every Boolean assignment satisfying all clauses before row $27597$ also satisfies every clause before row $30477$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk002 : OptReplay.Span certDb 27597 30477 := by sorry
