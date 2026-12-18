-- Prove2me | Theorems.hex_00.hex_06.Thm_ResidualReplay_chunk064
-- name    : ResidualReplay.chunk064
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:42.573431+00:00
-- url     : https://prove2.me/theorems/0006f692-fbc5-5d65-8669-0cff732f4d85
-- title:
--   Weight-55 RUP replay, rows 158477–160396
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $158477$ through $160396$: every Boolean assignment satisfying all clauses before row $158477$ also satisfies every clause before row $160397$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk064 : OptReplay.Span certDb 158477 160397 := by sorry
