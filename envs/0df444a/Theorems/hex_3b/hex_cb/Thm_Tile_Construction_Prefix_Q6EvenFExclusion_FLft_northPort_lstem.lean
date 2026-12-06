-- Prove2me | Theorems.hex_3b.hex_cb.Thm_Tile_Construction_Prefix_Q6EvenFExclusion_FLft_northPort_lstem
-- name    : Tile.Construction.Prefix.Q6EvenFExclusion.FLft.northPort_lstem
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:51:56.276007+00:00
-- url     : https://prove2.me/theorems/3bcbe63c-5e44-5865-b31c-7a99e8d9d905
-- title:
--   Lemma northPort_lstem (Prefix.EvenFLft)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.Q6EvenFExclusion.FLft.northPort_lstem` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.EvenFLft`). Source docstring: Every LIFT_1 north17 station port: parity, then (at either parity) the state name. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenFLft.lean#L313

import Definitions.hex_62.hex_10.Def_Tile_Construction_Prefix_ReceiverCentre_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Prefix.Q6EvenFExclusion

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

theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by sorry

end FLft

end Q6EvenFExclusion

end Prefix

end Construction

end Tile
