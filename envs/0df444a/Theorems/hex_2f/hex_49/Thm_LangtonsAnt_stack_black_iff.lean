-- Prove2me | Theorems.hex_2f.hex_49.Thm_LangtonsAnt_stack_black_iff
-- name    : LangtonsAnt.stack_black_iff
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:18.899063+00:00
-- url     : https://prove2.me/theorems/2f49bad6-b3be-5911-9897-55743a3668ef
-- title:
--   Characterization of black cells in a white-filled stacked state
-- statement:
--   Let $As$ be a list of layers and $\sigma$ a state such that `Stacked As` holds and, for every layer $A \in As$, the four-level fill band below $A$'s seam is all white in $\sigma$: $\forall z,\; A.s - 4 \le A.L.\mathrm{lev}(z) < A.s \implies \sigma.\mathrm{col}(z) = \mathrm{false}$. Then for every cell $y \in \mathbb{Z}^2$:
--
--   $$(\mathrm{stack}_{As}(\sigma)).\mathrm{col}(y) = \mathrm{true} \iff \exists z \in \mathbb{Z}^2,\; \sigma.\mathrm{col}(z) = \mathrm{true} \land \mathrm{mvs}_{As}(z) = y.$$
--
--   This identifies stacked stretches of finite black-cell configurations with exact parametric families obtained by moving each initial black cell via `mvs As`.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.stack_black_iff` in `LangtonsAnt.StretchMany` (lines 869–888).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L869-L888

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.stack_black_iff : ∀ {As : List Layer} {σ : State}, Stacked As →
    All (fun A => ∀ z, A.s - 4 ≤ A.L.lev z → A.L.lev z < A.s → σ.col z = false) As →
    ∀ y, (stack As σ).col y = true ↔ ∃ z, σ.col z = true ∧ mvs As z = y := by sorry
