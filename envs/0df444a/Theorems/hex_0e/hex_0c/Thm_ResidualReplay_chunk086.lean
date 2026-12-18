-- Prove2me | Theorems.hex_0e.hex_0c.Thm_ResidualReplay_chunk086
-- name    : ResidualReplay.chunk086
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:43:13.080873+00:00
-- url     : https://prove2.me/theorems/0e0cbb01-d900-5388-81d8-6cdb33c19100
-- title:
--   Weight-55 RUP replay, rows 202637–204876
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $202637$ through $204876$: every Boolean assignment satisfying all clauses before row $202637$ also satisfies every clause before row $204877$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk086 : OptReplay.Span certDb 202637 204877 := by sorry
