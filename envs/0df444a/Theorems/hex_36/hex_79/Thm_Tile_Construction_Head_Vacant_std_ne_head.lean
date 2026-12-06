-- Prove2me | Theorems.hex_36.hex_79.Thm_Tile_Construction_Head_Vacant_std_ne_head
-- name    : Tile.Construction.Head.Vacant.std_ne_head
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:57:07.022915+00:00
-- url     : https://prove2.me/theorems/367918c0-2de3-5941-82b0-70737b334304
-- title:
--   Lemma std_ne_head (Head.Vacant)
-- statement:
--   Auxiliary lemma `Tile.Construction.Head.Vacant.std_ne_head` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Head.Vacant`). Source docstring: **A standard chain cell is never a HEAD of another block** unless it is a last-TDN-pass cell at local `(-1, 18, -6)`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/Vacant.lean#L252

import Definitions.hex_c7.hex_02.Def_Tile_Construction_Chain_CrossSplit
import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Head.Vacant

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Model.ServiceInstallLayout (destination exitSide incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame ptOf)

theorem std_ne_head (n : ℕ) (B : Position 2) (s : ℕ)
    {l : Tile.Construction.Chain.Footprint.ChainLeg}
    (hl' : l ∈ Tile.Construction.Chain.Footprint.chainLegs n) (hk : l.kind = .std) {i : ℤ}
    (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Tile.Construction.Model.Scale.Pt}
    (hu : Tile.Construction.Chain.Footprint.stdBox n u) (y : Position 2) (side : Fin 4) (hy : y ≠ B)
    (heq : Tile.Construction.Chain.RetentionHome.place n
        (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u) =
      Tile.Construction.Progress.CaseNoHead.headSite n y side) :
    ∃ s' : Tile.Construction.Chain.RetentionHome.Site,
        Tile.Construction.Chain.CrossSplit.siteLeg n s' = l ∧
      ((s' = .c0tdn ∧ i = 11) ∨ (s' = .c1tdn ∧ i = 8) ∨ (s' = .c3tdn ∧ i = 2)) ∧
      u = (-1, 18, -6) := by sorry

end Vacant

end Head

end Construction

end Tile
