-- Prove2me | Theorems.hex_23.hex_59.Thm_LangtonsAnt_allBelow_spec
-- name    : LangtonsAnt.allBelow_spec
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:43.526958+00:00
-- url     : https://prove2.me/theorems/2359d5ec-e7d4-594b-aef3-7f106b84de96
-- title:
--   Universal specification of bounded natural-number Boolean loop
-- statement:
--   Let $f : \mathbb{N} \to \mathrm{Bool}$ and $n \in \mathbb{N}$. If $\mathrm{allBelow}\;f\;n = \mathrm{true}$, then $f$ holds on every natural number strictly below $n$:
--
--   $$\mathrm{allBelow}\;f\;n = \mathrm{true} \implies \forall i < n,\; f\;i = \mathrm{true}.$$
--
--   This extracts pointwise verification facts from the nested bounded loops scanning half-strips in windowed highway certificate checks.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 440–448).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L440-L448

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.allBelow_spec {f : Nat → Bool} : ∀ {n : Nat}, allBelow f n = true → ∀ i, i < n → f i = true := by sorry
