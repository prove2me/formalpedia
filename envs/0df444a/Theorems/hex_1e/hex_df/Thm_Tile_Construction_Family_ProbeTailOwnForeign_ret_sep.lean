-- Prove2me | Theorems.hex_1e.hex_df.Thm_Tile_Construction_Family_ProbeTailOwnForeign_ret_sep
-- name    : Tile.Construction.Family.ProbeTailOwnForeign.ret_sep
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:45:44.030571+00:00
-- url     : https://prove2.me/theorems/1edf1035-1182-574f-978c-b4ac1e7289c6
-- title:
--   Lemma ret_sep (Family.ProbeTailOwnForeign)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.ProbeTailOwnForeign.ret_sep` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.ProbeTailOwnForeign`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/ProbeTailOwnForeign.lean#L174

import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnForeign

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.FrameZero.ProbeTailOwnClass (HP5 HProbe HReset P5Cls)

open Tile.Construction.Probe.TailOwnPlatform (Absent Owner)

theorem ret_sep : ∀ p ∈ retStems, Sep p HP5 := by sorry

end ProbeTailOwnForeign

end Family

end Construction

end Tile
