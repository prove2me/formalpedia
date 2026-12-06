-- Prove2me | Theorems.hex_48.hex_18.Thm_Tile_Construction_Chain_TemplatesAll_outCells_box
-- name    : Tile.Construction.Chain.TemplatesAll.outCells_box
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:54:16.151976+00:00
-- url     : https://prove2.me/theorems/481815b8-9ab9-578b-863b-7b451f5bea98
-- title:
--   Lemma outCells_box (Chain.TemplatesAll)
-- statement:
--   Auxiliary lemma `Tile.Construction.Chain.TemplatesAll.outCells_box` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Chain.TemplatesAll`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/TemplatesAll.lean#L77

import Definitions.hex_41.hex_43.Def_Tile_Construction_Chain_TemplatesAll
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplatesAll

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.RetentionHome (Lz)

open Tile.Construction.Model.Scale (Pt)

theorem outCells_box (n : ℕ) : ∀ u ∈ outCells n, stdBox n u := by sorry

end TemplatesAll

end Chain

end Construction

end Tile
