-- Prove2me | Theorems.hex_33.hex_15.Thm_LangtonsAnt_highway_lemma
-- name    : LangtonsAnt.highway_lemma
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:34.890809+00:00
-- url     : https://prove2.me/theorems/3315ca58-5e01-5528-a1e6-2c38436b485d
-- title:
--   Highway Lemma for Langton's ant
-- statement:
--   Let $s$ be any state of Langton's ant on $\mathbb{Z}^2$, $P > 0$ a period, $v \in \mathbb{Z}^2$ a displacement vector, and $R \subseteq \mathbb{Z}^2$ a forward-invariant region satisfying $R + v \subseteq R$. Suppose that during the first $P$ steps from $s$, every visited cell lies in $R$, the heading returns to $s.\mathrm{dir}$ at step $P$, the position shifts by $v$ (i.e., $p_P = p_0 + v$), and the coloring inside $R$ shifts by $v$ (i.e., $c_P(z + v) = c_0(z)$ for all $z \in R$). Then the orbit repeats with period $P$ and drift $v$ forever:
--
--   $$\forall n \in \mathbb{N}, \quad p_{n + P} = p_n + v.$$
--
--   This is the fundamental certificate engine enabling finite verification of eternal periodic highway motion for any initial configuration.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/HighwayLemma.lean#L154-L200

import Definitions.hex_65.hex_d3.Def_LangtonsAnt_HighwayLemma
open LangtonsAnt

theorem LangtonsAnt.highway_lemma (s : State) (P : Nat) (v : Cell) (R : Cell → Prop)
    (hP : 0 < P)
    (hR : ∀ z, R z → R (z + v))
    (hpath : ∀ j, j < P → R (run j s).pos)
    (hdir : (run P s).dir = s.dir)
    (hpos : (run P s).pos = s.pos + v)
    (hcol : ∀ z, R z → (run P s).col (z + v) = s.col z) :
    ∀ n, (run (n + P) s).pos = (run n s).pos + v := by sorry
