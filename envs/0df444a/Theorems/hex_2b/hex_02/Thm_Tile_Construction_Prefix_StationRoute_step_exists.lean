-- Prove2me | Theorems.hex_2b.hex_02.Thm_Tile_Construction_Prefix_StationRoute_step_exists
-- name    : Tile.Construction.Prefix.StationRoute.step_exists
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:06:52.531927+00:00
-- url     : https://prove2.me/theorems/2b028abb-69b9-5388-bc20-f026e74c3e21
-- title:
--   Lemma step_exists (Prefix.StationRoute)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.StationRoute.step_exists` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.StationRoute`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationRoute.lean#L95

import Definitions.hex_6a.hex_80.Def_Tile_Construction_Prefix_StationRoute
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL occAtG)

theorem step_exists (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    ∃ out, LocalStepOK SL idx (occAtG (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b
        false)
      (route s b) k) ⟨(route s b)[k], out, (route s b)[k + 1]⟩ := by sorry

end StationRoute

end Prefix

end Construction

end Tile
