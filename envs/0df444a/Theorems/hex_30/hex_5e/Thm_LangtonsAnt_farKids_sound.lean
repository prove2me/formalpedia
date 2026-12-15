-- Prove2me | Theorems.hex_30.hex_5e.Thm_LangtonsAnt_farKids_sound
-- name    : LangtonsAnt.farKids_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:55.371433+00:00
-- url     : https://prove2.me/theorems/305e29fe-aaee-5299-bf1e-f0b0c6945587
-- title:
--   Depth-$2$ soundness of child-box reduction for far first-cell families
-- statement:
--   Let $j \in \mathbb{N}$, $g : \mathrm{List}\;\mathbb{Z}$, and $\mathrm{kids} : \mathrm{List}\;\mathrm{Box}$. Suppose $\mathrm{farKids}\;j\;g = \mathrm{some}\;\mathrm{kids}$ and every box $K \in \mathrm{kids}$ satisfies
--
--   $$\forall \rho\;t,\; \mathrm{FirstAt}\;(\mathrm{boxAt}\;K\;\rho)\;t \implies \mathrm{Closed}\;1\;(\mathrm{boxAt}\;K\;\rho)\;(t + 1).$$
--
--   Then for every period index $n \in \mathbb{N}$ and every time $t \in \mathbb{N}$, letting $z_n = \mathrm{bpos}\;(P \cdot 141 + j) + \mathrm{Cell.nsmul}\;n\;\mathrm{Drift.mm.vec}$,
--
--   $$\mathrm{FirstAt}\;[z_n]\;t \implies \mathrm{Closed}\;2\;[z_n]\;(t + 1).$$
--
--   This reduces the infinite one-parameter family of far first cells in residue class $j \bmod 104$ to finitely many depth-$1$ two-black-cell box obligations.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.ThreeCells` (lines 128–156).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ThreeCells.lean#L128-L156

import Definitions.hex_e8.hex_b9.Def_LangtonsAnt_ThreeCells
open LangtonsAnt

theorem LangtonsAnt.farKids_sound {j : Nat} {g : List Int} {kids : List Box} (hk : farKids j g = some kids)
    (hkids : ∀ K, K ∈ kids → ∀ ρ t, FirstAt (boxAt K ρ) t → Closed 1 (boxAt K ρ) (t + 1)) (n : Nat) :
    ∀ t, FirstAt [bpos (P * 141 + j) + Cell.nsmul n Drift.mm.vec] t →
      Closed 2 [bpos (P * 141 + j) + Cell.nsmul n Drift.mm.vec] (t + 1) := by sorry
