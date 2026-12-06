-- Prove2me | Theorems.hex_1d.hex_70.Thm_Tile_Construction_Family_OwnedFamF_FLft_allIn_stationPiece
-- name    : Tile.Construction.Family.OwnedFamF.FLft.allIn_stationPiece
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:50:47.306433+00:00
-- url     : https://prove2.me/theorems/1d704f22-d588-5d52-bbb6-77ced1dbac0a
-- title:
--   Lemma allIn_stationPiece (Family.OwnedFamFLft)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamF.FLft.allIn_stationPiece` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamFLft`). Source docstring: Every face of a LIFT_1 source station carries a rename-stable stem. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamFLft.lean#L646

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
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

theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (stationPiece p s b) := by sorry

end FLft

end OwnedFamF

end Family

end Construction

end Tile
