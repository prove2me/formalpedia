-- Prove2me | Theorems.hex_04.hex_f1.Thm_LangtonsAnt_lin_split
-- name    : LangtonsAnt.lin_split
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:39.585692+00:00
-- url     : https://prove2.me/theorems/04f1deb1-d99a-54d5-91b6-bd4dae716356
-- title:
--   Evaluation of a linear combination under parameter splitting
-- statement:
--   Let $\nu : \mathbb{N} \to \mathbb{N}$, $ns, i, j \in \mathbb{N}$ with $j \le \nu\;i$, $V : \mathrm{List}\;\mathrm{Cell}$ with $V.\mathrm{length} = ns$, and $u : \mathrm{Cell}$. Lowering parameter $i$ to $\nu\;i - j$ and assigning the fresh parameter $ns$ to value $j$ with shift vector $u + \mathrm{vecOf}\;0\;V\;i$ yields
--
--   $$\mathrm{lin}\;(\mathrm{upd}\;(\mathrm{upd}\;\nu\;i\;(\nu\;i - j))\;ns\;j)\;0\;(V \mathbin{+\!\!+} [u + \mathrm{vecOf}\;0\;V\;i]) = \mathrm{lin}\;\nu\;0\;V + \mathrm{Cell.nsmul}\;j\;u.$$
--
--   This reparameterization turns a crossing-block index constrained by $j \le \nu(i)$ into an independent free parameter while adding displacement $j \cdot u$.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.KidsParam` (lines 255–271).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/KidsParam.lean#L255-L271

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
open LangtonsAnt

theorem LangtonsAnt.lin_split (ν : Nat → Nat) (ns i j : Nat) (hj : j ≤ ν i) (V : List Cell)
    (hV : V.length = ns) (u : Cell) :
    lin (upd (upd ν i (ν i - j)) ns j) 0 (V ++ [u + vecOf 0 V i]) = lin ν 0 V + Cell.nsmul j u := by sorry
