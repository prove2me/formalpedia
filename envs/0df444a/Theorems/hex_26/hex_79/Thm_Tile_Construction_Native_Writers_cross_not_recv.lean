-- Prove2me | Theorems.hex_26.hex_79.Thm_Tile_Construction_Native_Writers_cross_not_recv
-- name    : Tile.Construction.Native.Writers.cross_not_recv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:42:25.554363+00:00
-- url     : https://prove2.me/theorems/26798e6f-ac1e-5ddd-820f-61c688dbfd47
-- title:
--   Lemma cross_not_recv (Native.Writers)
-- statement:
--   Auxiliary lemma `Tile.Construction.Native.Writers.cross_not_recv` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Native.Writers`). Source docstring: **The seam field, unconditionally**: no crossing cell of any sender is a receiver-family cell (so `cross_recv_hand` holds vacuously). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/Writers.lean#L152

import Definitions.hex_c7.hex_02.Def_Tile_Construction_Chain_CrossSplit
import Definitions.hex_a4.hex_0f.Def_Tile_Construction_Native_Writers
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Native.Writers

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx chainRouteIdx)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Intake.LaneExtra (keyPos)

theorem cross_not_recv (n : ℕ) (b c : Macro) (p : Cell)
    (hp : p ∈ crossCells n (Tile.Construction.Chain.CrossSplit.passTemplates n) b)
        (hr : p ∈ recvOwn n c) :
    False := by sorry

end Writers

end Native

end Construction

end Tile
