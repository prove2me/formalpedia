-- Prove2me | Theorems.hex_1b.hex_89.Thm_Tile_Construction_Intake_DesiredTakeContinuation_specified_continuation_exists
-- name    : Tile.Construction.Intake.DesiredTakeContinuation.specified_continuation_exists
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:27:56.731136+00:00
-- url     : https://prove2.me/theorems/1b89fdc4-3de4-4b99-840c-c693d40ae2bb
-- title:
--   Lemma specified_continuation_exists (Intake.DesiredTakeContinuation)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DesiredTakeContinuation.specified_continuation_exists` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DesiredTakeContinuation`). Source docstring: All static continuation facts are constructed for the requested binding tile. The facing bay is supplied; ambient compatibility and a delivery prefix are not asserted. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DesiredTakeContinuation.lean#L397

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.DesiredTakeContinuation

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.Chain Tile.Construction.Progress.ColoredOneStep

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Progress.CaseClaimNoEntry

theorem specified_continuation_exists
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
    (y : Position 2) (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat)
    (t : TileType 2 (GluePort code.Label)) (ht : t ∈ (code.system hcode).tileSet)
    (hb : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e) :
    ∃ (take : SelectStationRole) (rest : List Move),
      let c := Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion
      let script := desiredList (hcode := hcode) (hseed := hseed) c take
      ScriptRole hcode hseed c take ∧ take.IsTake ∧
      script = Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length y c.side ::
          rest ∧
      script.getLast? = some (take.position,take.tile) ∧
      Tile.Construction.Intake.DeliveryLinks.Serial script ∧
      (∀ a ∈ script, a.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ∧
      (∀ a ∈ script, Tile.Construction.Progress.FiniteEnvelope.InCube code y a.1) ∧
      SiteConsistent script ∧
      ∀ X : RawAssembly 3 (GluePort String),
        (∀ a ∈ script, X a.1 = some a.2) →
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
            y = some t := by sorry

end

end DesiredTakeContinuation

end Intake

end Construction

end Tile
