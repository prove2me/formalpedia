-- Prove2me | Theorems.hex_0f.hex_eb.Thm_Tile_Construction_Passes_Delay_TailRegistration_trv_source_apart
-- name    : Tile.Construction.Passes.Delay.TailRegistration.trv_source_apart
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:10:22.614416+00:00
-- url     : https://prove2.me/theorems/0feb6157-91a9-523f-aea1-b0767cce6823
-- title:
--   Lemma trv_source_apart (Passes.Delay.TailRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.TailRegistration.trv_source_apart` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.TailRegistration`). Source docstring: Complete actual TRAVEL source, including closed station labels and all original keyed route repetitions. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/TailRegistration.lean#L951

import Definitions.hex_a2.hex_85.Def_Tile_Construction_Passes_Delay_TailRegistration
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem trv_source_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) : TileApart t := by sorry

end

end TailRegistration

end Delay

end Passes

end Construction

end Tile
