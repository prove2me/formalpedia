-- Prove2me | Theorems.hex_1e.hex_ae.Thm_Tile_Construction_Family_OwnedFamF_FLft_lft_stem
-- name    : Tile.Construction.Family.OwnedFamF.FLft.lft_stem
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:56:47.240122+00:00
-- url     : https://prove2.me/theorems/1eae6f3e-4824-41b6-9e9d-e669172086c8
-- title:
--   Lemma lft_stem (Family.OwnedFamFLft)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamF.FLft.lft_stem` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamFLft`). Source docstring: **LFT stems.** Every present face of every generator tile of the R5 LFT String family — the sheared LIFT_1 stations and keyed routes, and the sheared LFT.2/3 copy passes — carries a label that begins with a separating literal stem. LIFT_1 labels have rename-stable literal heads (`c43-r1-north[`, `c43-r1-guide…`, `c43-r1-edge[`, `c43-r1-reset-…`, `c43-r1-shear[`); the copy renaming keeps those heads (`replace_keep`), the mode suffix only appends, the receiver launch is a north17 port, and the shear adds only `c43-r1-shear[` bridge labels. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamFLft.lean#L817

import Definitions.hex_37.hex_d7.Def_Tile_Construction_Family_OwnedFamFStems
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Seed.RootedNative (NoStartIn)

namespace FLft

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

theorem lft_stem :
    Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by sorry

end FLft

end OwnedFamF

end Family

end Construction

end Tile
