-- Prove2me | Theorems.hex_29.hex_d6.Thm_Tile_Construction_Return_RetEntryCover_ret_entry_cover
-- name    : Tile.Construction.Return.RetEntryCover.ret_entry_cover
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:56:49.893731+00:00
-- url     : https://prove2.me/theorems/29d6f292-8d9c-592f-92ea-e3c584e32198
-- title:
--   Lemma ret_entry_cover (Return.RetEntryCover)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.RetEntryCover.ret_entry_cover` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.RetEntryCover`). Source docstring: **Every RET need of an actual RET registration has an actual source recipe**, with the unchanged need index. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RetEntryCover.lean#L209

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.RetEntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.EntryAncestry (RBefore rPhase)

open Tile.Checker.TreeStock (pos)

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem ret_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (index : Fin (ctx.retMoves hcode hseed).length)
    (hreg : reg.source = .receiver ctx (.ret index))
    (i : Fin (needs hcode hseed (.receiver ctx .ret)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx .ret)
      ((needs hcode hseed (.receiver ctx .ret)).get i)) := by sorry

end

end RetEntryCover

end Return

end Construction

end Tile
