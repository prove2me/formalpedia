-- Prove2me | Theorems.hex_24.hex_64.Thm_Tile_Construction_Return_KeyedReturnLinks_body_chain
-- name    : Tile.Construction.Return.KeyedReturnLinks.body_chain
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:25:52.971491+00:00
-- url     : https://prove2.me/theorems/24640e4c-a29b-5e9d-a81f-c62ac6656c25
-- title:
--   Lemma body_chain (Return.KeyedReturnLinks)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.KeyedReturnLinks.body_chain` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.KeyedReturnLinks`). Source docstring: The return body is a port chain. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/KeyedReturnLinks.lean#L274

import Definitions.hex_94.hex_15.Def_Tile_Construction_Return_OrderedMerge_grp
import Definitions.hex_90.hex_7e.Def_Tile_Construction_Transport_TrunkTraces_part2
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

theorem body_chain (m : Nat) : PortChain (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m) := by sorry

end KeyedReturnLinks

end Return

end Construction

end Tile
