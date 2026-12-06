-- Prove2me | Theorems.hex_45.hex_dc.Thm_Tile_Construction_Chain_EntryCover_chain_entry_cover
-- name    : Tile.Construction.Chain.EntryCover.chain_entry_cover
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:06:00.853572+00:00
-- url     : https://prove2.me/theorems/45dc258d-1ea3-4555-916b-943cc078aa49
-- title:
--   Lemma chain_entry_cover (Chain.EntryCover)
-- statement:
--   Auxiliary lemma `Tile.Construction.Chain.EntryCover.chain_entry_cover` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Chain.EntryCover`). Source docstring: Every actual CHAIN entry need has its source recipe. The inherited stop reuses the exact previous Q6 material receipt; all other blockers have literal same-context Q6 source writers strictly before this entry. There is no geometry, material, writer, or source-cover producer premise. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/EntryCover.lean#L344

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Chain.Q6PriorWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Tower.PredCell

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Chain.Q6PriorWriters

set_option autoImplicit false

namespace Tile.Construction.Chain.Q6ChainGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

end Tile.Construction.Chain.Q6ChainGeometry

namespace Tile.Construction.Chain.EntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem chain_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (hreg : reg.source = .receiver context (.chain index)) (first : index.val = 0)
    (i : Fin (needs hcode hseed (.receiver context .chain)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .chain)
      ((needs hcode hseed (.receiver context .chain)).get i)) := by sorry

end EntryCover

end Chain

end Construction

end Tile
