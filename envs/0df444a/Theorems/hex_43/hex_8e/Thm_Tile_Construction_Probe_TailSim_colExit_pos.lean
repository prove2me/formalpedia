-- Prove2me | Theorems.hex_43.hex_8e.Thm_Tile_Construction_Probe_TailSim_colExit_pos
-- name    : Tile.Construction.Probe.TailSim.colExit_pos
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:40:05.286728+00:00
-- url     : https://prove2.me/theorems/438eab20-f751-41f8-af30-f518d62341c1
-- title:
--   Lemma colExit_pos (Probe.TailSim)
-- statement:
--   Auxiliary lemma `Tile.Construction.Probe.TailSim.colExit_pos` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Probe.TailSim`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailSim.lean#L137

import Definitions.hex_bd.hex_26.Def_Tile_Construction_Prefix_ProbeTailDrivers
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem colExit_pos (s : Fin 4) (p : Parity) (final : Bool) :
    (colExitS s p final).1 = (dec (Tile.Construction.Probe.Reset.colExit p final)).1 := by sorry

end TailSim

end Probe

end Construction

end Tile
