-- Prove2me | Theorems.hex_43.hex_21.Thm_LangtonsAnt_fill_white_par
-- name    : LangtonsAnt.fill_white_par
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:04.627845+00:00
-- url     : https://prove2.me/theorems/43217c48-d3b8-5ac5-b051-21a06c6a27ce
-- title:
--   White lower fill strip survives an upper parallel stretch
-- statement:
--   Let $L : \mathrm{Leveling}$, seams $a, b \in \mathbb{Z}$ with $a \le b$, $n \in \mathbb{N}$, and $\sigma : \mathrm{State}$. If the lower fill strip $[a - 4, a)$ is white in $\sigma$ ($\forall z,\; a - 4 \le L.\mathrm{lev}(z) < a \implies \sigma.\mathrm{col}(z) = \mathrm{false}$), then it remains white after stretching $n$ times at the upper seam $b$:
--
--   $$\forall y \in \mathbb{Z}^2,\; a - 4 \le L.\mathrm{lev}(y) < a \implies (\mathrm{stretchN}(L, b, n, \sigma)).\mathrm{col}(y) = \mathrm{false}.$$
--
--   This supplies the outer white-fill hypothesis of `stretch2_black_iff` for parallel two-parameter families.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1991–1997).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1991-L1997

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.fill_white_par {L : Leveling} {a b : Int} (hab : a ≤ b) (n : Nat) (σ : State)
    (hw₁ : ∀ z, a - 4 ≤ L.lev z → L.lev z < a → σ.col z = false) :
    ∀ y, a - 4 ≤ L.lev y → L.lev y < a → (stretchN L b n σ).col y = false := by sorry
