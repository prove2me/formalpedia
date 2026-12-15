-- Prove2me | Theorems.hex_18.hex_5b.Thm_LangtonsAnt_scratch_sound
-- name    : LangtonsAnt.scratch_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:39.900034+00:00
-- url     : https://prove2.me/theorems/185bde25-2970-56ca-8ee8-163328dad352
-- title:
--   Soundness of closing a single state from its initial configuration
-- statement:
--   Let $r \in \mathbb{N}$, let $f : \mathrm{List}\;\mathrm{Cell} \to \mathrm{CSt} \to \mathrm{Std.HashSet}\;\mathrm{Cell} \to \mathrm{Bool}$ satisfy $\mathrm{StateSound}\;r\;f$, let $\mathrm{fuel} \in \mathbb{N}$, and let $\zeta : \mathrm{List}\;\mathrm{Cell}$. If $\mathrm{scratch}\;f\;\mathrm{fuel}\;\zeta = \mathrm{true}$, then for every time $t \in \mathbb{N}$ at which the head cell of $\zeta$ is visited for the first time,
--
--   $$\mathrm{FirstAt}\;\zeta\;t \implies \mathrm{Closed}\;r\;\zeta\;(t + 1).$$
--
--   This connects constant box leaves (given only as black-cell lists) to state verifiers that begin from the snapshot at the first contact with the head cell.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.CloseState` (lines 320–331).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CloseState.lean#L320-L331

import Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
open LangtonsAnt

theorem LangtonsAnt.scratch_sound {r : Nat} {f : List Cell → CSt → Std.HashSet Cell → Bool} (hf : StateSound r f)
    {fuel : Nat} {ζ : List Cell} (h : scratch f fuel ζ = true) :
    ∀ t, FirstAt ζ t → Closed r ζ (t + 1) := by sorry
