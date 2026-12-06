-- Prove2me | Theorems.hex_33.hex_13.Thm_Tile_Construction_Odd_AlignSourceInverse_odd_align_rendered_inv
-- name    : Tile.Construction.Odd.AlignSourceInverse.odd_align_rendered_inv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:54:34.336595+00:00
-- url     : https://prove2.me/theorems/33131556-258a-5b9a-bb0f-4a353b2bd75d
-- title:
--   Lemma odd_align_rendered_inv (Odd.AlignHeaderAndEntry)
-- statement:
--   Auxiliary lemma `Tile.Construction.Odd.AlignSourceInverse.odd_align_rendered_inv` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Odd.AlignHeaderAndEntry`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Odd/AlignHeaderAndEntry.lean#L596

import Definitions.hex_ad.hex_0f.Def_Tile_Construction_Native_DispData_grp
import Definitions.hex_46.hex_78.Def_Tile_Construction_Select_BF0eOut_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

theorem odd_align_rendered_inv (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (hf : Tile.Construction.Native.SelectClassifier.renderSelect side true t zm =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)
        (Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align))) :
    Tile.Construction.Native.SelectClassifier.renderSelect side true t =
      Tile.Construction.Select.SeamReification.cbpHeader side true 0 := by sorry

end AlignSourceInverse

end Odd

end Construction

end Tile
