-- Prove2me | Theorems.hex_41.hex_04.Thm_LangtonsAnt_OnHighway_of_reaches
-- name    : LangtonsAnt.OnHighway.of_reaches
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:53.600358+00:00
-- url     : https://prove2.me/theorems/4104abe4-d5f3-5fa4-9329-a989e28413b6
-- title:
--   Implication from drift-indexed highway reachability to `OnHighway`
-- statement:
--   Let $w \in \mathrm{Drift}$ be one of the four diagonal highway drifts $(\pm 2, \pm 2)$ and let $\sigma$ be any state of Langton's ant on $\mathbb{Z}^2$. If $\mathrm{ReachesHighway}\; w\; \sigma$ holds (there exists $K \in \mathbb{N}$ such that $(\mathrm{run}\; (K + j + P)\; \sigma).\mathrm{pos} = (\mathrm{run}\; (K + j)\; \sigma).\mathrm{pos} + w.\mathrm{vec}$ for all $j \in \mathbb{N}$, with $P = 104$), then $\mathrm{OnHighway}\; \sigma$ holds:
--
--   $$\mathrm{ReachesHighway}\; w\; \sigma \implies \mathrm{OnHighway}\; \sigma.$$
--
--   This translates the checker's drift-indexed reachability predicate into the self-contained `OnHighway` predicate of the top-level specification.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.OnHighway.of_reaches` in module `LangtonsAnt.Symmetry` (lines 80–85).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Symmetry.lean#L80-L85

import Definitions.hex_9a.hex_42.Def_LangtonsAnt_Symmetry
open LangtonsAnt

theorem LangtonsAnt.OnHighway.of_reaches {w : Drift} {σ : State} (h : ReachesHighway w σ) : OnHighway σ := by sorry
