-- Prove2me | Theorems.hex_1d.hex_54.Thm_Tile_Construction_Seed_Delivery_delivery_of_seedCentre
-- name    : Tile.Construction.Seed.Delivery.delivery_of_seedCentre
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:16:17.143795+00:00
-- url     : https://prove2.me/theorems/1d54ef52-8a75-4f2c-9d18-589bd6a0905b
-- title:
--   Lemma delivery_of_seedCentre (Seed.Delivery)
-- statement:
--   Auxiliary lemma `Tile.Construction.Seed.Delivery.delivery_of_seedCentre` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Seed.Delivery`). Source docstring: Complete seed-neighbour branch of DeliveryScript, with pre=[] and no future occurrence or carried ambient-compatibility hypothesis. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Delivery.lean#L135

import Definitions.hex_4d.hex_ca.Def_Tile_Construction_Seed_DesiredReceiver
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Seed.Delivery

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryScript

open Tile.Construction.Seed.DesiredReceiver (context)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
    Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem delivery_of_seedCentre (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (e : Direction 2) (u t : TileType 2 (GluePort code.Label))
    (hy : alpha.1 y=none) (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e)
    (tau : TileType 3 (GluePort String))
    (hp : (simulator code hcode hseed).seed (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed (Position.translate e.step y))
          (Tile.Construction.Model.Repr.centerOff code.tiles.length))=some tau)
    (hd : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf tau=some
        u) :
    ∃ w : DeliveryWitness (hcode := hcode) G y e t,w.pre=[] := by sorry

end

end Delivery

end Seed

end Construction

end Tile
