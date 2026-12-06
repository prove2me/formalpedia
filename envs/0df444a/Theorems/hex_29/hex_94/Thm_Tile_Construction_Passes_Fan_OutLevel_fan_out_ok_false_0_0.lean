-- Prove2me | Theorems.hex_29.hex_94.Thm_Tile_Construction_Passes_Fan_OutLevel_fan_out_ok_false_0_0
-- name    : Tile.Construction.Passes.Fan.OutLevel.fan_out_ok_false_0_0
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:17:52.340008+00:00
-- url     : https://prove2.me/theorems/2994ef6c-7f51-5f81-88ef-2acd8360affd
-- title:
--   Lemma fan_out_ok_false_0_0 (Passes.Fan.OutLevel)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fan.OutLevel.fan_out_ok_false_0_0` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fan.OutLevel`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/OutLevel.lean#L313

import Definitions.hex_9b.hex_b6.Def_Tile_Construction_Passes_Fan_Level
import Definitions.hex_a4.hex_40.Def_Tile_Construction_Passes_Fan_OutLevel
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option Elab.async false

namespace Tile.Construction.Passes.Fan.OutLevel

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Fan.Level (fanLevel)

open Tile.Construction.Passes.Cbp.Level (cbpLevel cbpGeom)

theorem fan_out_ok_false_0_0 :
    pairOK (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
    (couple 0) = true := by sorry

end OutLevel

end Fan

end Passes

end Construction

end Tile
