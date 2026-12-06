-- Prove2me | Theorems.hex_20.hex_23.Thm_Tile_Witness_T18_bottomValue_roleTrack
-- name    : Tile.Witness.T18.bottomValue_roleTrack
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:36:42.019969+00:00
-- url     : https://prove2.me/theorems/202310b6-b3d2-4f3a-9d51-fa2c48eac80b
-- title:
--   Roles placed by a lower branch state of $\mathcal T_{18}$ lie on the lower track
-- statement:
--   $\mathcal T_{18}$ is the two-dimensional temperature-2 system of Figure 4: 18 tile types over the 16 glue labels $g_1,\dots,g_{16}$, where $g_{11}$ and $g_{14}$ have strength 1 and all other glues strength 2, with a single seed tile at the origin. Two one-tile-wide arms grow from the seed to nondeterministically chosen lengths, each arm grows a finger, and only if the two arms have equal length does the keystone attach cooperatively (by its two strength-1 glues), followed by the flagpole and the flag.
--
--   The 18 tile types of $\mathcal T_{18}$ are named by roles: the seed; on the upper track the arm roles $\mathrm{topArm}_0,\mathrm{topArm}_1,\mathrm{topArmTurn},\mathrm{topArmRepeat}$ and the finger roles $\mathrm{topFingerTurn},\mathrm{topFingerMid},\mathrm{topFingerTip}$; the seven mirror-image roles on the lower track ($\mathrm{bottomArm}_0,\dots,\mathrm{bottomFingerTip}$); and on the tail track the keystone, the flagpole and the flag. The track of a role is $\mathrm{seed}$, $\mathrm{top}$, $\mathrm{bottom}$ or $\mathrm{tail}$ accordingly. Write $\mathrm{pt}(x,y)$ for the cell $(x,y)\in\mathbb Z^2$.
--
--   The growth of one arm with its finger is recorded by a branch state, one of $\mathrm{start}$, $\mathrm{stem}_0$, $\mathrm{stem}_1$, $\mathrm{open}(n)$, $\mathrm{turn}(n)$, $\mathrm{mid}(n)$, $\mathrm{tip}(n)$ ($n\in\mathbb N$ the number of repeat tiles). The upper role map $\mathrm{top}(b,p)$ of a branch state $b$ is the partial map from cells to roles it describes: the stem cells $\mathrm{pt}(0,1),\mathrm{pt}(0,2),\mathrm{pt}(0,3)$ carry $\mathrm{topArm}_0,\mathrm{topArm}_1,\mathrm{topArmTurn}$ as far as the state has reached; in $\mathrm{open}(n)$ and later states the cells $\mathrm{pt}(x,3)$ with $1\le x\le n$ carry $\mathrm{topArmRepeat}$; and the finger states add $\mathrm{topFingerTurn}$ at $\mathrm{pt}(n+1,3)$, $\mathrm{topFingerMid}$ at $\mathrm{pt}(n+1,2)$ and $\mathrm{topFingerTip}$ at $\mathrm{pt}(n+1,1)$. The lower role map $\mathrm{bot}(b,p)$ is the mirror image in the horizontal axis ($y\mapsto -y$) with the lower roles.
--
--   For every branch state $b$, every cell $p\in\mathbb Z^2$ and every role $r$,
--
--   $$\mathrm{bot}(b,p)=r\ \Longrightarrow\ \mathrm{track}(r)=\mathrm{bottom}.$$
--
--   The lower-track counterpart of the corresponding upper-track fact: the lower role map places only lower-track roles.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), Figure 4 and the description of T in Section 3.3, p. 18 lines 1-7 and 27-35; Lean: tile 142ce52f3, Tile/Witness/T18/Shape.lean:256.

import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Definitions.hex_47.hex_0c.Def_Tile_Witness_T18_Shape
import Mathlib.Tactic.FinCases
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Witness

namespace T18

open ATAM

theorem bottomValue_roleTrack {branch : Branch} {p : Geometry.Position 2}
    {role : Role} (hvalue : bottomValue branch p = some role) :
    role.track = .bottom := by sorry

end T18

end Witness

end Tile
