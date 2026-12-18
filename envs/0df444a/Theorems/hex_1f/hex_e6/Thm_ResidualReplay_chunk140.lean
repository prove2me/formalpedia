-- Prove2me | Theorems.hex_1f.hex_e6.Thm_ResidualReplay_chunk140
-- name    : ResidualReplay.chunk140
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:14:46.483086+00:00
-- url     : https://prove2.me/theorems/1fe68a5f-78e3-52e5-a3e6-8fb76680a5b2
-- title:
--   Weight-55 RUP replay, rows 311117–313036
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $311117$ through $313036$: every Boolean assignment satisfying all clauses before row $311117$ also satisfies every clause before row $313037$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk140 : OptReplay.Span certDb 311117 313037 := by sorry
