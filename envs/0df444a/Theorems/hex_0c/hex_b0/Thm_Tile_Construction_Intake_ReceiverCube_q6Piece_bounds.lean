-- Prove2me | Theorems.hex_0c.hex_b0.Thm_Tile_Construction_Intake_ReceiverCube_q6Piece_bounds
-- name    : Tile.Construction.Intake.ReceiverCube.q6Piece_bounds
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:30:51.01106+00:00
-- url     : https://prove2.me/theorems/0cb0bcfd-c47a-5253-86d2-b78ec3260763
-- title:
--   Lemma q6Piece_bounds (Intake.ReceiverCube)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.ReceiverCube.q6Piece_bounds` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.ReceiverCube`). Source docstring: Every cell of a typed odd Q6 station piece on a delivered word lies in the box `[-98,31]×[-1,25]×[-18,7]`: its coordinate list is the generated geometry (`delivered_station_positions`), which `qGeoBoxOK_true` bounds. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/ReceiverCube.lean#L557

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

theorem q6Piece_bounds {d0 d1 mark : Bool} {c : List (Bool × Bool)}
    {fs : List (Bool × List (Bool × Bool))}
        {body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol}
    {ds : List Bool} (word : List Bool)
    (hword : word = Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body
        ds)
    (hfs : fs.length = 14) (j : ℕ) (hj : j < word.length)
    {m : Position 3 × TileType 3 (GluePort String)}
    (hm : m ∈ q6SourcePiece true (q6StateBefore word j) (word.get ⟨j,hj⟩)) :
    (-98 ≤ m.1 0 ∧ m.1 0 ≤ 31) ∧ (-1 ≤ m.1 1 ∧ m.1 1 ≤ 25) ∧ (-18 ≤ m.1 2 ∧ m.1 2 ≤ 7) := by sorry

end Q6

end

end ReceiverCube

end Intake

end Construction

end Tile
