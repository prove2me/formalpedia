-- Prove2me | Theorems.hex_01.hex_20.Thm_Tile_Construction_Family_OwnedFamF_FTdm_tdm_stem
-- name    : Tile.Construction.Family.OwnedFamF.FTdm.tdm_stem
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:26:44.788402+00:00
-- url     : https://prove2.me/theorems/01206869-8945-5378-a4b8-b02f352f1f0a
-- title:
--   Lemma tdm_stem (Family.OwnedFamFTdm)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamF.FTdm.tdm_stem` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamFTdm`). Source docstring: **TDM component stems.** Every nonblank face label of every generator of the TDM component family (sheared stations and their bridges, guide, fork, sheared keyed return route) begins with a separating literal stem. Proof: case on the four subfamilies of `component_stock` and on each tile constructor; every label constructor begins with a `c43-r1-north[…`, `c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…` literal. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamFTdm.lean#L1119

import Definitions.hex_37.hex_d7.Def_Tile_Construction_Family_OwnedFamFStems
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF.FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

open TdmHard in
theorem tdm_stem :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by sorry

end FTdm

end OwnedFamF

end Family

end Construction

end Tile
