-- Prove2me | Theorems.hex_0f.hex_9f.Thm_Tile_Construction_Select_Select_BF1e_align_headerCheck
-- name    : Tile.Construction.Select.Select.BF1e.align_headerCheck
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:21:54.577424+00:00
-- url     : https://prove2.me/theorems/0f9f1d7a-e9f4-4c7b-8425-a7b68d5c70c6
-- title:
--   Lemma align_headerCheck (Select.BF1eInstance)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.Select.BF1e.align_headerCheck` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.BF1eInstance`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF1eInstance.lean#L80

import Definitions.hex_21.hex_bd.Def_Tile_Construction_Select_BF1oGenerated_grp
import Definitions.hex_1d.hex_e7.Def_Tile_Construction_Select_Table
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem align_headerCheck : data.headerScanCheckB (alignCodeOf alignCode) alignStart (ph0, aq0) = true := by sorry

end BF1e

end Select

end Select

end Construction

end Tile
