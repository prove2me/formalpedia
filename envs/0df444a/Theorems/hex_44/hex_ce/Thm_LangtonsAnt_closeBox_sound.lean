-- Prove2me | Theorems.hex_44.hex_ce.Thm_LangtonsAnt_closeBox_sound
-- name    : LangtonsAnt.closeBox_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:40.025831+00:00
-- url     : https://prove2.me/theorems/44ce64f5-4f13-5b12-8d13-03f41e60fb00
-- title:
--   Soundness of oracle-driven box closure
-- statement:
--   Let $Q : \mathrm{List}\;\mathrm{Cell} \to \mathrm{Prop}$, $\mathrm{single} : \mathbb{N} \to \mathrm{List}\;\mathrm{Cell} \to \mathrm{Bool}$, $\mathrm{leaf} : \mathbb{N} \to \mathrm{Box} \to \mathrm{Line} \to \mathrm{List}\;\mathrm{Use} \to \mathrm{Bool}$, $\mathrm{oracle} : \mathrm{Box} \to \mathrm{List}\;\mathbb{Z}$, and $B : \mathrm{Box}$. Assume $\forall f\;\zeta,\; \mathrm{single}\;f\;\zeta = \mathrm{true} \implies Q\;\zeta$ and $\forall k\;B\;l\;us,\; \mathrm{leafFits}\;k\;B\;l\;us = \mathrm{true} \implies \mathrm{leaf}\;k\;B\;l\;us = \mathrm{true} \implies \forall \nu,\; Q\;(\mathrm{boxAt}\;B\;\nu)$. Then
--
--   $$\mathrm{closeBox}\;\mathrm{single}\;\mathrm{leaf}\;\mathrm{oracle}\;B = \mathrm{true} \implies \forall \nu,\; Q\;(\mathrm{boxAt}\;B\;\nu).$$
--
--   This wraps `closeT` with an untrusted per-box certificate oracle and forms the top-level box verifier at every level of the covering.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.CloseState` (lines 508–516).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CloseState.lean#L508-L516

import Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
open LangtonsAnt

theorem LangtonsAnt.closeBox_sound {Q : List Cell → Prop} {single : Nat → List Cell → Bool}
    {leaf : Nat → Box → Line → List Use → Bool} {oracle : Box → List Int} {B : Box}
    (hsingle : ∀ f ζ, single f ζ = true → Q ζ)
    (hleaf : ∀ k B l us, leafFits k B l us = true → leaf k B l us = true → ∀ ν, Q (boxAt B ν))
    (h : closeBox single leaf oracle B = true) : ∀ ν, Q (boxAt B ν) := by sorry
