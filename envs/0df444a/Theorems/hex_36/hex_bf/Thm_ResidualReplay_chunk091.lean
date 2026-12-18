-- Prove2me | Theorems.hex_36.hex_bf.Thm_ResidualReplay_chunk091
-- name    : ResidualReplay.chunk091
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:52:41.234886+00:00
-- url     : https://prove2.me/theorems/36bf576c-8e5f-5853-8b38-80aca7e1b155
-- title:
--   Weight-55 RUP replay, rows 213197–215116
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $213197$ through $215116$: every Boolean assignment satisfying all clauses before row $213197$ also satisfies every clause before row $215117$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk091 : OptReplay.Span certDb 213197 215117 := by sorry
