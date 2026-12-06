-- Prove2me | Theorems.hex_25.hex_92.Thm_Tile_Witness_T18_bondStrength_eq_two_iff_strongForward
-- name    : Tile.Witness.T18.bondStrength_eq_two_iff_strongForward
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:36:50.181801+00:00
-- url     : https://prove2.me/theorems/2592ba29-d590-4d51-86e2-c12923d39603
-- title:
--   The strength-two bonds of $\mathcal T_{18}$ are exactly its forward growth edges, in either orientation
-- statement:
--   $\mathcal T_{18}$ is the two-dimensional temperature-2 system of Figure 4: 18 tile types over the 16 glue labels $g_1,\dots,g_{16}$, where $g_{11}$ and $g_{14}$ have strength 1 and all other glues strength 2, with a single seed tile at the origin. Two one-tile-wide arms grow from the seed to nondeterministically chosen lengths, each arm grows a finger, and only if the two arms have equal length does the keystone attach cooperatively (by its two strength-1 glues), followed by the flagpole and the flag.
--
--   The 18 tile types of $\mathcal T_{18}$ are named by roles: the seed; on the upper track the arm roles $\mathrm{topArm}_0,\mathrm{topArm}_1,\mathrm{topArmTurn},\mathrm{topArmRepeat}$ and the finger roles $\mathrm{topFingerTurn},\mathrm{topFingerMid},\mathrm{topFingerTip}$; the seven mirror-image roles on the lower track ($\mathrm{bottomArm}_0,\dots,\mathrm{bottomFingerTip}$); and on the tail track the keystone, the flagpole and the flag. The track of a role is $\mathrm{seed}$, $\mathrm{top}$, $\mathrm{bottom}$ or $\mathrm{tail}$ accordingly. Write $\mathrm{pt}(x,y)$ for the cell $(x,y)\in\mathbb Z^2$.
--
--   Write $t(r)$ for the tile type of role $r$ and, for tile types $a,b$ and a direction $\delta\in\{N,E,S,W\}$, $\mathrm{bond}(a,b,\delta)$ for the strength of the bond formed when $b$ sits next to $a$ in direction $\delta$ (the glue strength if the two facing glues are the same label, $0$ otherwise). The forward edge relation $\mathrm{F}(c,\delta,q)$ (``a child of role $c$ attaches to a parent of role $q$ lying in direction $\delta$ from it'') is the following list of 20 triples: $\mathrm{topArm}_0,S,\mathrm{seed}$; $\mathrm{topArm}_1,S,\mathrm{topArm}_0$; $\mathrm{topArmTurn},S,\mathrm{topArm}_1$; $\mathrm{topArmRepeat},W,\mathrm{topArmTurn}$; $\mathrm{topArmRepeat},W,\mathrm{topArmRepeat}$; $\mathrm{topFingerTurn},W,\mathrm{topArmTurn}$; $\mathrm{topFingerTurn},W,\mathrm{topArmRepeat}$; $\mathrm{topFingerMid},N,\mathrm{topFingerTurn}$; $\mathrm{topFingerTip},N,\mathrm{topFingerMid}$; the same nine for the lower track with $N$ and $S$ exchanged; $\mathrm{flagpole},W,\mathrm{keystone}$; $\mathrm{flag},W,\mathrm{flagpole}$. For all roles $c,q$ and every direction $\delta$,
--
--   $$\mathrm{bond}\bigl(t(c),t(q),\delta\bigr)=2\iff \mathrm{F}(c,\delta,q)\ \vee\ \mathrm{F}(q,\bar\delta,c),$$
--
--   where $\bar\delta$ is the opposite direction.
--
--   This is the finite glue-table fact behind the normal form of $\mathcal T_{18}$: the only strength-two contacts are the advertised growth edges, so every attachment at temperature 2 not through the keystone's two strength-1 glues follows one of them.
--
--   **Formalization Note** The statement is a finite check over $18\times18\times4$ cases of the literal Figure-4 glue table.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), Figure 4 and the description of T in Section 3.3, p. 18 lines 1-7 and 27-35; Lean: tile 142ce52f3, Tile/Witness/T18/Frontier.lean:187.

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Definitions.hex_61.hex_96.Def_Tile_Witness_T18_Frontier
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Witness

namespace T18

open ATAM

theorem bondStrength_eq_two_iff_strongForward (child parent : Role)
    (direction : Geometry.Direction 2) :
    bondStrength gluePhysics.interactionLaw
        (tile child) (tile parent) direction = 2 ↔
      StrongForward child direction parent ∨
        StrongForward parent direction.opposite child := by sorry

end T18

end Witness

end Tile
