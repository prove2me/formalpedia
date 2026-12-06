-- Prove2me | Theorems.hex_2e.hex_c4.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_has_tilde
-- name    : Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:14:24.046088+00:00
-- url     : https://prove2.me/theorems/2ec4ef02-a958-5937-b624-70213ee451ad
-- title:
--   Lemma tdm_has_tilde (Passes.Tdm.CrossOrient)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.CrossOrient`). Source docstring: Every original TDM receiving label carries an actual mode token. The outer shear contains the original crossed mode-suffixed label. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/CrossOrient.lean#L213

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.CrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab)

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

theorem tdm_has_tilde {L : String} {d : Direction 3} (h : RecvTdm L d) :
    '~' ∈ L.toList := by sorry

end CrossOrient

end Tdm

end Passes

end Construction

end Tile
