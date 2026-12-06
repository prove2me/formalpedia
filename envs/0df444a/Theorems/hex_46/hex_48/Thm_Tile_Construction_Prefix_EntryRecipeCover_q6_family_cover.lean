-- Prove2me | Theorems.hex_46.hex_48.Thm_Tile_Construction_Prefix_EntryRecipeCover_q6_family_cover
-- name    : Tile.Construction.Prefix.EntryRecipeCover.q6_family_cover
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:55:59.974998+00:00
-- url     : https://prove2.me/theorems/4648e9e3-1cdb-54dd-994f-179f04256cf6
-- title:
--   Lemma q6_family_cover (Prefix.EntryRecipeCover)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.EntryRecipeCover.q6_family_cover` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.EntryRecipeCover`). Source docstring: The entire Q6 family in the original EntryRecipeCover binders. The exact stage equality recovers the actual receiver context and transports the whole dependent needs family, including its unchanged requested index. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EntryRecipeCover.lean#L77

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.EntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial Tile.Construction.Passes.Cbp.MaterialStep

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem q6_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source)
    (context : ReceiverContext code)
    (hstage : stage reg.source = some (.receiver context .q6))
    (i : Fin (needs hcode hseed (.receiver context .q6)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) := by sorry

end

end EntryRecipeCover

end Prefix

end Construction

end Tile
