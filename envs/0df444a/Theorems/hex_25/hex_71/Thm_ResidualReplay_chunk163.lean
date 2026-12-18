-- Prove2me | Theorems.hex_25.hex_71.Thm_ResidualReplay_chunk163
-- name    : ResidualReplay.chunk163
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:31:08.53326+00:00
-- url     : https://prove2.me/theorems/257167f6-f74d-5da3-873d-deaa59d205cd
-- title:
--   Weight-55 RUP replay, rows 350797–352076
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $350797$ through $352076$: every Boolean assignment satisfying all clauses before row $350797$ also satisfies every clause before row $352077$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk163 : OptReplay.Span certDb 350797 352077 := by sorry
