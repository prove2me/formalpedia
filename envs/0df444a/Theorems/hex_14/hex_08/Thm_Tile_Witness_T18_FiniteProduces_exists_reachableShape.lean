-- Prove2me | Theorems.hex_14.hex_08.Thm_Tile_Witness_T18_FiniteProduces_exists_reachableShape
-- name    : Tile.Witness.T18.FiniteProduces.exists_reachableShape
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:36:50.550807+00:00
-- url     : https://prove2.me/theorems/14084b83-38e8-4e61-b851-c6649fca83bf
-- title:
--   Every finite production of $\mathcal T_{18}$ is a reachable coordinate shape (sound normal form)
-- statement:
--   $\mathcal T_{18}$ is the two-dimensional temperature-2 system of Figure 4: 18 tile types over the 16 glue labels $g_1,\dots,g_{16}$, where $g_{11}$ and $g_{14}$ have strength 1 and all other glues strength 2, with a single seed tile at the origin. Two one-tile-wide arms grow from the seed to nondeterministically chosen lengths, each arm grows a finger, and only if the two arms have equal length does the keystone attach cooperatively (by its two strength-1 glues), followed by the flagpole and the flag.
--
--   The 18 tile types of $\mathcal T_{18}$ are named by roles: the seed; on the upper track the arm roles $\mathrm{topArm}_0,\mathrm{topArm}_1,\mathrm{topArmTurn},\mathrm{topArmRepeat}$ and the finger roles $\mathrm{topFingerTurn},\mathrm{topFingerMid},\mathrm{topFingerTip}$; the seven mirror-image roles on the lower track ($\mathrm{bottomArm}_0,\dots,\mathrm{bottomFingerTip}$); and on the tail track the keystone, the flagpole and the flag. The track of a role is $\mathrm{seed}$, $\mathrm{top}$, $\mathrm{bottom}$ or $\mathrm{tail}$ accordingly. Write $\mathrm{pt}(x,y)$ for the cell $(x,y)\in\mathbb Z^2$.
--
--   The growth of one arm with its finger is recorded by a branch state, one of $\mathrm{start}$, $\mathrm{stem}_0$, $\mathrm{stem}_1$, $\mathrm{open}(n)$, $\mathrm{turn}(n)$, $\mathrm{mid}(n)$, $\mathrm{tip}(n)$ ($n\in\mathbb N$ the number of repeat tiles). The upper role map $\mathrm{top}(b,p)$ of a branch state $b$ is the partial map from cells to roles it describes: the stem cells $\mathrm{pt}(0,1),\mathrm{pt}(0,2),\mathrm{pt}(0,3)$ carry $\mathrm{topArm}_0,\mathrm{topArm}_1,\mathrm{topArmTurn}$ as far as the state has reached; in $\mathrm{open}(n)$ and later states the cells $\mathrm{pt}(x,3)$ with $1\le x\le n$ carry $\mathrm{topArmRepeat}$; and the finger states add $\mathrm{topFingerTurn}$ at $\mathrm{pt}(n+1,3)$, $\mathrm{topFingerMid}$ at $\mathrm{pt}(n+1,2)$ and $\mathrm{topFingerTip}$ at $\mathrm{pt}(n+1,1)$. The lower role map $\mathrm{bot}(b,p)$ is the mirror image in the horizontal axis ($y\mapsto -y$) with the lower roles.
--
--   A shape is a triple $(b_{\mathrm{top}},b_{\mathrm{bot}},t)$ of an upper branch state, a lower branch state and a tail stage ($t$ absent, or keystone, flagpole or flag placed at column $n+1$, $n+2$, $n+3$ of the axis $y=0$). Its role map is
--   $$\mathrm{roleAt}(s,p)=\begin{cases}\mathrm{seed}&p=(0,0)\\ \mathrm{top}(b_{\mathrm{top}},p)&\text{if defined}\\ \mathrm{bot}(b_{\mathrm{bot}},p)&\text{if defined}\\ \text{the tail role at }p&\text{otherwise (possibly undefined)},\end{cases}$$
--   read in this priority order, and its assembly $\mathrm{asm}(s)$ places at every cell $p$ the tile type of the role $\mathrm{roleAt}(s,p)$ (no tile where it is undefined). A shape is reachable when it is obtained from the initial shape (both branches $\mathrm{start}$, tail absent) by finitely many of the advertised one-tile control transitions: stem, turn, repeat or finger steps of either branch at the cells listed above, and the keystone, flagpole and flag steps once both branches are at $\mathrm{tip}(n)$ for the same $n$.
--
--   For every assembly state $\alpha$ of $\mathcal T_{18}$ (a stable assembly over its glue labels), if $\alpha$ is produced from the seed assembly by finitely many attachment steps of $\mathcal T_{18}$, then
--
--   $$\exists\,s\ \bigl(s\text{ is reachable}\ \wedge\ \alpha=\mathrm{asm}(s)\bigr).$$
--
--   This is the exact description of all finite producible assemblies of $\mathcal T_{18}$ that the non-simulation proofs use: every producible assembly is two arms of some lengths with partial or complete fingers, and a keystone, flagpole and flag only when both fingers are complete at the same column. The paper describes this growth in words with Figure 4; the statement here is its precise form.
--
--   **Formalization Note** "Finitely many attachment steps" is the reflexive-transitive closure of the single-tile attachment relation at temperature 2 from the seed state; the equality is between raw assemblies (maps from cells to optional tile types).
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), Figure 4 and the description of T in Section 3.3, p. 18 lines 1-7 and 27-35; Lean: tile 142ce52f3, Tile/Witness/T18/Frontier.lean:1229.

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_16.hex_9f.Def_Tile_Witness_T18_Production
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Witness

namespace T18

open ATAM

theorem FiniteProduces.exists_reachableShape {state : system.State}
    (hproduces : system.FiniteProduces system.seedState state) :
    ∃ shape, ShapeReachable shape ∧ state.1 = shapeAssembly shape := by sorry

end T18

end Witness

end Tile
