-- Prove2me | Theorems.hex_41.hex_cc.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_0e
-- name    : Tile.Construction.Passes.Out.PrefixEffectBF.fact_0e
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:01:49.737106+00:00
-- url     : https://prove2.me/theorems/41cc153a-b657-41ad-9c34-390b2b296ba2
-- title:
--   Lemma fact_0e (Passes.Out.PrefixEffectBF)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Out.PrefixEffectBF.fact_0e` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Out.PrefixEffectBF`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/PrefixEffectBF.lean#L79

import Definitions.hex_55.hex_40.Def_Tile_Construction_Passes_Out_PrefixEffect
import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffectBF

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.TraceTable (recTree TreeOK)

theorem fact_0e : OutPrefixEffectFact BF.outTable := by sorry

end PrefixEffectBF

end Out

end Passes

end Construction

end Tile
