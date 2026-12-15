-- Prove2me | Theorems.hex_38.hex_a2.Thm_LangtonsAnt_mvs_ge
-- name    : LangtonsAnt.mvs_ge
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:04.852973+00:00
-- url     : https://prove2.me/theorems/38a25586-bddf-553c-9c6c-6a2e5134eebc
-- title:
--   Preservation of lower level bounds by transparent stacks
-- statement:
--   Let $L : \mathrm{Leveling}$, $\mathrm{lo}, \mathrm{hi} \in \mathbb{Z}$, and $\mathrm{As} : \mathrm{List}\;\mathrm{Layer}$ satisfy $\mathrm{All}(\mathrm{Transp}(L, \mathrm{lo}, \mathrm{hi}), \mathrm{As})$. For any threshold $c \in \mathbb{Z}$ with $\mathrm{lo} \le c \le \mathrm{hi}$ and any cell $p \in \mathbb{Z}^2$ with $c \le L.\mathrm{lev}(p)$, the displaced cell remains at or above $c$:
--
--   $$c \le L.\mathrm{lev}(p) \implies c \le L.\mathrm{lev}(\mathrm{mvs}(\mathrm{As}, p)).$$
--
--   This symmetric counterpart to `mvs_lt` preserves high-side seam bounds across an inner transparent stack.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.StretchMany` (lines 201–208).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L201-L208

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt
variable {L : Leveling} {lo hi : Int}

theorem LangtonsAnt.mvs_ge {As : List Layer} (h : All (Transp L lo hi) As) {c : Int} (h1 : lo ≤ c) (h2 : c ≤ hi)
    (p : Cell) (hp : c ≤ L.lev p) : c ≤ L.lev (mvs As p) := by sorry
