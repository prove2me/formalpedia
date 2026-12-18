-- Prove2me | Theorems.hex_0a.hex_e0.Thm_ResidualReplay_chunk115
-- name    : ResidualReplay.chunk115
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:05:16.55497+00:00
-- url     : https://prove2.me/theorems/0ae0e910-d767-5c23-bb8d-015bfc8752a1
-- title:
--   Weight-55 RUP replay, rows 264397–266316
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $264397$ through $266316$: every Boolean assignment satisfying all clauses before row $264397$ also satisfies every clause before row $266317$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk115 : OptReplay.Span certDb 264397 266317 := by sorry
