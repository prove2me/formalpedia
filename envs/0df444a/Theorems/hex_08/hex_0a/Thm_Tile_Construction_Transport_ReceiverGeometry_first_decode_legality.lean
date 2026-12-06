-- Prove2me | Theorems.hex_08.hex_0a.Thm_Tile_Construction_Transport_ReceiverGeometry_first_decode_legality
-- name    : Tile.Construction.Transport.ReceiverGeometry.first_decode_legality
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:43:57.532805+00:00
-- url     : https://prove2.me/theorems/080ac1b8-8103-5eff-8831-353911942e31
-- title:
--   Lemma first_decode_legality (Transport.ReceiverGeometry)
-- statement:
--   Auxiliary lemma `Tile.Construction.Transport.ReceiverGeometry.first_decode_legality` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Transport.ReceiverGeometry`). Source docstring: **`I2Open.first_decode_legality`**, exact type, no premise. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Transport/ReceiverGeometry.lean#L117

import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
import Definitions.hex_f2.hex_53.Def_Tile_Construction_Passes_Out_Word_grp
import Definitions.hex_6f.hex_e1.Def_Tile_Construction_Passes_Lift_LftCodebook
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Transport.ReceiverGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame HandoffTarget)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Passes.Out.CarriedWord (outSide)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem first_decode_legality :
    ∀ (certificate : Certificate), Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ∀ {before after : (simulator code hcode hseed).State},
        (simulator code hcode hseed).OneStepEvent before after →
        (simulator code hcode hseed).Producible before →
        ∀ (history : SourceHistory code hcode hseed after)
          (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
          Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.AuthenticatedMaterials ancestry →
          ∀ (x : Position 2) (tile : TileType 2 (GluePort code.Label)),
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice before.1 x = none →
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice after.1 x =
              some tile →
            ∀ alpha : (code.system hcode).State, (code.system hcode).Producible alpha →
              alpha.1 = (representation code hcode hseed).represented
                  Tile.Construction.Encoding.GridLayout.slice before.1 →
              (code.system hcode).CanAttach alpha x tile := by sorry

end ReceiverGeometry

end Transport

end Construction

end Tile
