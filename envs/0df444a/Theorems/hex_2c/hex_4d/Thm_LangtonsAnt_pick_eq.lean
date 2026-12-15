-- Prove2me | Theorems.hex_2c.hex_4d.Thm_LangtonsAnt_pick_eq
-- name    : LangtonsAnt.pick_eq
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:11.521663+00:00
-- url     : https://prove2.me/theorems/2c4d16d5-a48a-50ea-be83-665d90b19048
-- title:
--   List-splitting identity for stretch selection
-- statement:
--   For every index $k \in \mathbb{N}$ and stretch lists $cs, bs, \mathrm{rest} : \mathrm{List}\; \mathrm{Spec}$ and stretch $x : \mathrm{Spec}$, if `pick k cs = some (bs, x, rest)`, then $cs$ splits around $x$ as:
--
--   $$\mathrm{pick}\; k\; cs = \mathrm{some}\; (bs, x, \mathrm{rest}) \implies cs = bs \mathbin{+\!\!+} (x :: \mathrm{rest}).$$
--
--   This decomposes a stretch stack into outer stretches $bs$, the active stretch $x$ at index $k$, and inner stretches $\mathrm{rest}$ when applying guard rules.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.pick_eq` in module `LangtonsAnt.CheckerMany` (lines 206–222).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CheckerMany.lean#L206-L222

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
open LangtonsAnt

theorem LangtonsAnt.pick_eq : ∀ (k : Nat) (cs : List Spec) {bs : List Spec} {x : Spec} {rest : List Spec},
    pick k cs = some (bs, x, rest) → cs = bs ++ x :: rest := by sorry
