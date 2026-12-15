-- Prove2me | Theorems.hex_1a.hex_68.Thm_LangtonsAnt_exists_min
-- name    : LangtonsAnt.exists_min
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:36.753309+00:00
-- url     : https://prove2.me/theorems/1a6829b2-b554-5ad6-91cd-a3d7d648769a
-- title:
--   Well-ordering principle for predicates on $\mathbb{N}$
-- statement:
--   For every predicate $p : \mathbb{N} \to \mathrm{Prop}$, if there exists $t \in \mathbb{N}$ satisfying $p(t)$, then there exists a least such natural number:
--
--   $$(\exists t,\; p(t)) \implies \exists t,\; p(t) \land \forall t' < t,\; \neg p(t').$$
--
--   This provides the first-contact timestamp needed to order black-cell encounters along a Langton's ant trajectory.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.exists_min` in `LangtonsAnt.Reduce` (lines 30–38).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Reduce.lean#L30-L38

import Definitions.hex_6f.hex_38.Def_LangtonsAnt_Reduce
open LangtonsAnt

theorem LangtonsAnt.exists_min (p : Nat → Prop) (h : ∃ t, p t) : ∃ t, p t ∧ ∀ t', t' < t → ¬ p t' := by sorry
