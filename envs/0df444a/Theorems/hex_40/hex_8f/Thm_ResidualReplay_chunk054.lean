-- Prove2me | Theorems.hex_40.hex_8f.Thm_ResidualReplay_chunk054
-- name    : ResidualReplay.chunk054
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:06.28768+00:00
-- url     : https://prove2.me/theorems/408f55d9-3f40-5733-8e08-fabd7c83aa07
-- title:
--   Weight-55 RUP replay, rows 140237–142156
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $140237$ through $142156$: every Boolean assignment satisfying all clauses before row $140237$ also satisfies every clause before row $142157$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk054 : OptReplay.Span certDb 140237 142157 := by sorry
