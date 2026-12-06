-- Prove2me | Theorems.hex_08.hex_ff.Thm_Tile_Construction_Prefix_StationContact_base_yp
-- name    : Tile.Construction.Prefix.StationContact.base_yp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:10:55.552581+00:00
-- url     : https://prove2.me/theorems/08ff6d91-af66-4105-bd79-3cd22f913343
-- title:
--   Lemma base_yp (Prefix.StationContact)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.StationContact.base_yp` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.StationContact`). Source docstring: The Z10B receivers of the fork's reset-start port: the working-reset head when the successor is `done`, and nothing otherwise. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationContact.lean#L431

import Definitions.hex_a5.hex_28.Def_Tile_Construction_FrameZero_Base_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.Station

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.Control

noncomputable section

theorem base_yp (s : State) (b : Bool) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock)
    (hf : y ym = some (labelSpell (.resetStart true (resetKey (step s b).2)))) :
    (step s b).2 = .done ∧ y = Tile.Construction.Prefix.WorkingReset.headTile := by sorry

end

end StationContact

end Prefix

end Construction

end Tile
