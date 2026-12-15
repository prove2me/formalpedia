-- Prove2me | Theorems.hex_3b.hex_c8.Thm_LangtonsAnt_applyEvsT_sound
-- name    : LangtonsAnt.applyEvsT_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:52.662234+00:00
-- url     : https://prove2.me/theorems/3bc848bf-4784-59dc-bf93-e08ea802b284
-- title:
--   Soundness of timed single-stretch block-event interpretation
-- statement:
--   Let $d : \mathrm{Drift}$, let $b : \mathrm{Block}$ satisfy `b.Ok τ`, let $n, k \in \mathbb{N}$, let $\sigma$ be a base state with initial seam $s_0 \in \mathbb{Z}$, let $\mathrm{evs} : \mathrm{List}\;\mathrm{Ev}$, let $s, s' \in \mathbb{Z}$, $x, m \in \mathbb{N}$, and $V : \mathrm{Cell} \to \mathrm{Prop}$. If `applyEvsT d b evs s = some (s', x)` and `GuardedT d.lvl P n σ s₀ k τ s m V` holds, then:
--
--   $$\mathrm{GuardedT}\; d.\mathrm{lvl}\; P\; n\; \sigma\; s_0\; k\; \tau\; s'\; (m + x)\; \left(\lambda z.\; V(z) \lor \left(0 < x \land \mathrm{CrossCells}\; d\; n\; \tau\; z\right)\right),$$
--
--   where `CrossCells d n τ z` asserts $\exists j \le n,\; \exists i < P,\; z = (\mathrm{run}_i(\tau)).\mathrm{pos} + j \cdot d.\mathrm{vec}$. This updates both the crossing count and visited-cell bound across one block during far first-cell visit-list enumeration.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.applyEvsT_sound` in `LangtonsAnt.CoverLists` (lines 155–225).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverLists.lean#L155-L225

import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists
open LangtonsAnt

theorem LangtonsAnt.applyEvsT_sound {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {n : Nat} {σ : State}
    {s₀ : Int} {k : Nat} :
    ∀ (evs : List Ev) (s s' : Int) (x m : Nat) (V : Cell → Prop),
      applyEvsT d b evs s = some (s', x) → GuardedT d.lvl P n σ s₀ k τ s m V →
      GuardedT d.lvl P n σ s₀ k τ s' (m + x) (fun z => V z ∨ (0 < x ∧ CrossCells d n τ z)) := by sorry
