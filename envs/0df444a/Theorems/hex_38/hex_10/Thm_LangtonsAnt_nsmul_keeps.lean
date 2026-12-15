-- Prove2me | Theorems.hex_38.hex_10.Thm_LangtonsAnt_nsmul_keeps
-- name    : LangtonsAnt.nsmul_keeps
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:05.690313+00:00
-- url     : https://prove2.me/theorems/381069bc-d98f-5922-bb84-7320bd515444
-- title:
--   Preservation of translation-invariant cell predicates under $\mathbb{N}$-multiples
-- statement:
--   Let $f : \mathrm{Cell} \to \mathrm{Prop}$ be a predicate on $\mathbb{Z}^2$ and let $u \in \mathbb{Z}^2$ be a cell displacement vector such that $\forall p,\; f(p) \implies f(p + u)$. Then for every $j \in \mathbb{N}$ and every cell $p \in \mathbb{Z}^2$:
--
--   $$f(p) \implies f(p + j \cdot u),$$
--
--   where $j \cdot u$ denotes `Cell.nsmul j u`. This elementary closure lemma lifts single-period invariance of half-planes to arbitrary non-negative multiples of a corridor drift during inserted blocks.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.nsmul_keeps` in `LangtonsAnt.StretchMany` (lines 381–389).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L381-L389

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.nsmul_keeps {f : Cell → Prop} {u : Cell} (h : ∀ p, f p → f (p + u)) :
    ∀ (j : Nat) (p : Cell), f p → f (p + Cell.nsmul j u) := by sorry
