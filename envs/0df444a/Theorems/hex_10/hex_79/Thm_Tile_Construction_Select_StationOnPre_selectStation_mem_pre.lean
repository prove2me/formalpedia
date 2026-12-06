-- Prove2me | Theorems.hex_10.hex_79.Thm_Tile_Construction_Select_StationOnPre_selectStation_mem_pre
-- name    : Tile.Construction.Select.StationOnPre.selectStation_mem_pre
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:27:54.33454+00:00
-- url     : https://prove2.me/theorems/10798337-e497-48cf-9ba7-b1bdd80d9fec
-- title:
--   Lemma selectStation_mem_pre (Select.StationOnPre)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.StationOnPre.selectStation_mem_pre` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.StationOnPre`). Source docstring: **AMB-PA (SELECT stations), assembler form.** Every actual old occurrence whose registered source is an owner-`x` SELECT station and whose site is a site of `pre sel bay fork` has its placed move in `pre sel bay fork`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/StationOnPre.lean#L98

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.StationOnPre

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

open Tile.Construction.Model.ServiceInstallLayout (rotSide)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem selectStation_mem_pre (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hown : (cert.ancestry.registration o).source.owner = x)
    (a : Tile.Construction.Intake.DeliveryLinks.Move) (ha : a ∈
        Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)
    (hsite : (cert.history.placement o).position = a.1) :
    ((cert.history.placement o).position, (cert.history.placement o).tile) ∈
      Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by sorry

end

end StationOnPre

end Select

end Construction

end Tile
