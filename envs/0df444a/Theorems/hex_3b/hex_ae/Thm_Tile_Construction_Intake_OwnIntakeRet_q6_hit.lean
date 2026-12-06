-- Prove2me | Theorems.hex_3b.hex_ae.Thm_Tile_Construction_Intake_OwnIntakeRet_q6_hit
-- name    : Tile.Construction.Intake.OwnIntakeRet.q6_hit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:30:32.932532+00:00
-- url     : https://prove2.me/theorems/3bae382c-3b8e-510f-9153-37220e5a0882
-- title:
--   Lemma q6_hit (Intake.OwnIntakeRet)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.OwnIntakeRet.q6_hit` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.OwnIntakeRet`). Source docstring: Every cell of a typed odd Q6 station piece on a delivered word is written by the generated Q6SER schedule at that station's column (`qSchedule_hit`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/OwnIntakeRet.lean#L446

import Definitions.hex_df.hex_56.Def_Tile_Construction_Prefix_ReaderChainMaterial
import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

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

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

theorem q6_hit (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C : ℕ) {d0 d1 mark : Bool}
    {c : List (Bool × Bool)}
    {fs : List (Bool × List (Bool × Bool))}
        {body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol}
    {ds : List Bool} (word : List Bool)
    (hword : word = Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body
        ds)
    (hfs : fs.length = 14) (j : ℕ) (hj : j < word.length)
    {m : Position 3 × TileType 3 (GluePort String)}
    (hm : m ∈ q6SourcePiece true (q6StateBefore word j) (word.get ⟨j,hj⟩)) :
    ∃ pl ∈ Tile.Construction.Prefix.ReaderChainMaterial.qSchedule S C word,
      pl.position = Tile.Construction.Chain.Chain.cp ((C : ℤ) + 1 -
          ((word.length - (j + 1) : ℕ) : ℤ))
        (Tile.Construction.Probe.RowReset.posCell m.1) := by sorry

end Q6

end

end OwnIntakeRet

end Intake

end Construction

end Tile
