-- Prove2me | Theorems.hex_03.hex_96.Thm_ResidualReplay_chunk144
-- name    : ResidualReplay.chunk144
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:21:28.947561+00:00
-- url     : https://prove2.me/theorems/0396d5db-567f-5eb9-9cc5-c2b6374af492
-- title:
--   Weight-55 RUP replay, rows 318477–320076
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $318477$ through $320076$: every Boolean assignment satisfying all clauses before row $318477$ also satisfies every clause before row $320077$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk144 : OptReplay.Span certDb 318477 320077 := by sorry
