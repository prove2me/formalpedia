-- Prove2me | Theorems.hex_3e.hex_ac.Thm_LangtonsAnt_kidOf_spec
-- name    : LangtonsAnt.kidOf_spec
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:40.055073+00:00
-- url     : https://prove2.me/theorems/3eac9f5c-080c-5944-8e14-f750c3fb59d4
-- title:
--   Completeness of child-box generation and pruning for a single entry
-- statement:
--   Let $ns \in \mathbb{N}$, $\mathrm{steps} : \mathrm{List}\;\mathrm{Entry}$, $\mathrm{par} : \mathrm{Box}$ with $\forall c \in \mathrm{par},\; c.2.\mathrm{length} = ns$, and $e : \mathrm{Entry}$ with $e.\mathrm{idsOk}\;ns = \mathrm{true}$. For every parameter assignment $\nu : \mathbb{N} \to \mathbb{N}$ and index $j \in \mathbb{N}$ satisfying $e.\mathrm{range.ok}\;\nu\;j$, at least one of the following holds:
--
--   1. $\exists e' \in \mathrm{steps},\; e'.\mathrm{at}\;\nu\;0 = e.\mathrm{at}\;\nu\;j$ (the cell was already visited before the contact);
--   2. $e.\mathrm{at}\;\nu\;j \in \mathrm{boxAt}\;\mathrm{par}\;\nu$ (the cell is already a black cell of the parent state);
--   3. $\exists K,\; \mathrm{kidOf}\;ns\;(\mathrm{beforeSet}\;\mathrm{steps})\;\mathrm{par}\;e = \mathrm{some}\;K \;\land\; \exists \rho,\; \mathrm{boxAt}\;K\;\rho = e.\mathrm{at}\;\nu\;j :: \mathrm{boxAt}\;\mathrm{par}\;\nu$.
--
--   This justifies pruning pre-visited cells, duplicate parent cells, and leading already-visited highway periods when forming child boxes from post-contact entries.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Kids` (lines 122–180).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Kids.lean#L122-L180

import Definitions.hex_86.hex_06.Def_LangtonsAnt_Kids
open LangtonsAnt

theorem LangtonsAnt.kidOf_spec {ns : Nat} {steps : List Entry} {par : Box} {e : Entry} (hok : e.idsOk ns = true)
    (hpar : ∀ c, c ∈ par → c.2.length = ns) (ν : Nat → Nat) (j : Nat) (hj : e.range.ok ν j) :
    (∃ e', e' ∈ steps ∧ e'.at ν 0 = e.at ν j) ∨ (e.at ν j ∈ boxAt par ν) ∨
    ∃ K, kidOf ns (beforeSet steps) par e = some K ∧ ∃ ρ, boxAt K ρ = e.at ν j :: boxAt par ν := by sorry
