-- Prove2me | Theorems.hex_08.hex_74.Thm_MRW20_thm_1_1_omega
-- name    : MRW20.thm_1_1_omega
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:17:01.983799+00:00
-- url     : https://prove2.me/theorems/0874ff99-f67b-426b-b5a6-30145cb11b97
-- title:
--   Theorem 1.1 for one-way-infinite paths
-- statement:
--   Let $\mathcal T=(T,\sigma,1)$, $|T|$, $|\sigma|$ and
--   $B=(8|T|)^{4|T|+1}(5|\sigma|+6)$ be as in Theorem 1.1. Let $R=R_0R_1R_2\cdots$ be a one-way-infinite
--   path: its tiles sit at pairwise distinct positions of $\mathbb Z^2$, and consecutive tiles are adjacent
--   and bind with positive strength. Suppose $R$ is producible by $\mathcal T$: all its tile types lie in
--   $T$, no position is occupied by $\sigma$, and $R_0$ binds to a tile of $\sigma$. If two tiles of $R$
--   differ by at least $B-1$ in the $x$-coordinate or in the $y$-coordinate, then some finite prefix of $R$
--   is pumpable, or some assembly producible from $\sigma$ places a tile different from $R_n$ at the position
--   of $R_n$ for some $n$.
--
--   Definition 1 of the paper admits infinite paths; this milestone is the theorem for them. It follows
--   from the finite form applied to a sufficiently long prefix.
--
--   *Formalization Note.* Same extent reading (S16) and anchoring (S04) as Theorem 1.1. "Pumpable" for an
--   infinite source means that a finite prefix is pumpable, and the pump is that prefix's pump word.
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Theorem 1.1 with Definition 1 (infinite paths). Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.theorem_1_1_omega (Tile/MRW20/Headline.lean).

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
import Definitions.hex_63.hex_5d.Def_Tile_MRW20_Main
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem thm_1_1_omega.{u} {Label : Type u} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemperature : S.TemperatureOne)
    (R : Tile.ATAM.Paths.TypedRay 2 S.glue.interactionLaw)
    (hR : ∃ parent, Tile.ATAM.Paths.RayAnchored S S.seedState parent R)
    (hlarge :
      Tile.MRW20.RayExtentAtLeast R 0
          ((Tile.MRW20.theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) ∨
        Tile.MRW20.RayExtentAtLeast R 1
          ((Tile.MRW20.theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    Tile.MRW20.RayPumpable S R ∨ Tile.MRW20.FragileRay S R := by sorry
end MRW20
