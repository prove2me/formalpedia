-- Prove2me | Theorems.hex_39.hex_12.Thm_Tile_Construction_Odd_CbpRegistration_Elbow_numeric_route
-- name    : Tile.Construction.Odd.CbpRegistration.Elbow.numeric_route
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-27T23:05:00.942348+00:00
-- url     : https://prove2.me/theorems/3912378e-e72f-5ff5-af5a-fb53fac50bc3
-- title:
--   Lemma numeric_route (Odd.CbpRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Odd.CbpRegistration.Elbow.numeric_route` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Odd.CbpRegistration`). Source docstring: The complete original odd route is valid after elbow surgery. All certificate premises concern the actual original row and its original key; no post-elbow route condition is carried as an assumption. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Odd/CbpRegistration.lean#L1228

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp
import Definitions.hex_a3.hex_f3.Def_Tile_Construction_Odd_CbpRegistration_part2
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Odd.CbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace Elbow

theorem numeric_route (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows)
    (ho : (Tile.Construction.Family.Select.oddData side).opts r.s r.b = [(r.bp,r.t)])
    (final : Bool)
    (live : final = true → (Tile.Construction.Family.Select.oddData side).keyOf r.t ∈
      (Tile.Construction.Family.Select.oddData side).liveKeys) :
    RouteOKC (numeric_system side) (selIndex (numeric_system side))
      (occList r.b final).toFinset
      ((Tile.Construction.Head.EvenCbpRegistration.route
          (Tile.Construction.Family.Select.oddData side).elbow r final).map fun m => (m,none)) := by sorry

end Elbow

end

end CbpRegistration

end Odd

end Construction

end Tile
