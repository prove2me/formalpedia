-- Prove2me | Theorems.hex_1d.hex_53.Thm_Tile_Construction_Intake_DeliveredContext_deliveredInput_shape
-- name    : Tile.Construction.Intake.DeliveredContext.deliveredInput_shape
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:25:00.43093+00:00
-- url     : https://prove2.me/theorems/1d539402-c695-5ff5-88a1-8e9402ac9945
-- title:
--   Lemma deliveredInput_shape (Intake.DeliveredContext)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveredContext.deliveredInput_shape` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveredContext`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveredContext.lean#L187

import Definitions.hex_6a.hex_b2.Def_Tile_Construction_Intake_SourceSelection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveredContext

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Passes.Out.CarriedWord (render digVal outMarks outSide)

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.PayloadScale (r5C r5M R5Shape)

open Tile.Construction.Prefix.Source (ReceiverContext receiverC receiverM receiverProbe)

noncomputable section

section CastFields

variable {C M C' M' : ℕ} (hC : C = C') (hM : M = M') (I : DeliveredInput C M)

end CastFields

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

theorem deliveredInput_shape (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    R5Shape code.tiles.length (deliveredInput hcode w dig u).counter0
      (deliveredInput hcode w dig u).fields (deliveredInput hcode w dig u).body
      (deliveredInput hcode w dig u).ds := by sorry

end

end DeliveredContext

end Intake

end Construction

end Tile
