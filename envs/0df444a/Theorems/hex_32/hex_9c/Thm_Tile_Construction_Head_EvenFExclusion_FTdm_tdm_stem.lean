-- Prove2me | Theorems.hex_32.hex_9c.Thm_Tile_Construction_Head_EvenFExclusion_FTdm_tdm_stem
-- name    : Tile.Construction.Head.EvenFExclusion.FTdm.tdm_stem
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:01:59.288307+00:00
-- url     : https://prove2.me/theorems/329c313b-b291-5a78-b45a-9e9e9c5ddba1
-- title:
--   Lemma tdm_stem (Head.EvenFTdm)
-- statement:
--   Auxiliary lemma `Tile.Construction.Head.EvenFExclusion.FTdm.tdm_stem` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Head.EvenFTdm`). Source docstring: **TDM component stems.** Every nonblank face label of every generator of the TDM component family (sheared stations and their bridges, guide, fork, sheared keyed return route) begins with a separating literal stem. Proof: case on the four subfamilies of `component_stock` and on each tile constructor; every label constructor begins with a `c43-r1-north[…`, `c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…` literal. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenFTdm.lean#L664

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

namespace FTdm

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

end EvenFExclusion

end Head

end Construction

end Tile
