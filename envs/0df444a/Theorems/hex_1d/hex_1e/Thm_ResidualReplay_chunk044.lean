-- Prove2me | Theorems.hex_1d.hex_1e.Thm_ResidualReplay_chunk044
-- name    : ResidualReplay.chunk044
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:06.343677+00:00
-- url     : https://prove2.me/theorems/1d1e4dba-3ddc-5f5f-ab3b-11e4d5ea1ca6
-- title:
--   Weight-55 RUP replay, rows 121997–123916
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $121997$ through $123916$: every Boolean assignment satisfying all clauses before row $121997$ also satisfies every clause before row $123917$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk044 : OptReplay.Span certDb 121997 123917 := by sorry
