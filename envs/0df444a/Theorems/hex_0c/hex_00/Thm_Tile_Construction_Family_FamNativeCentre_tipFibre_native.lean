-- Prove2me | Theorems.hex_0c.hex_00.Thm_Tile_Construction_Family_FamNativeCentre_tipFibre_native
-- name    : Tile.Construction.Family.FamNativeCentre.tipFibre_native
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T05:13:04.334701+00:00
-- url     : https://prove2.me/theorems/0c00aba6-d3b6-54d0-8938-6d7659e6e4a8
-- title:
--   Lemma tipFibre_native (Family.TipFibreCensus)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.FamNativeCentre.tipFibre_native` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.TipFibreCensus`). Source docstring: **`TipFibre frame`, for every outer frame `frame`**, from the two unconditional pieces here (every non-RACE55 family, and RACE55 itself) plus the four carried facts for `.cbp`'s station branch, `.q6e`, `.f` and `.z10b`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/TipFibreCensus.lean#L1420

import Definitions.hex_7e.hex_68.Def_Tile_Construction_Family_TipFibreCensus
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative

theorem tipFibre_native (hcb : CBPCodebookNamespaced) (hq6e : Q6ECodebookCentreFree)
    (hf : FCentreFree) (hz10b : Z10BCentreFree) (hRet : RetStripCentreSafe)
    (hRows : Repair194RowsAvoidK1) (frame : Fin 4) :
    TipFibre frame := by sorry

end FamNativeCentre

end Family

end Construction

end Tile
