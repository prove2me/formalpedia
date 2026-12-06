-- Prove2me | Theorems.hex_0b.hex_b1.Thm_Tile_Construction_Passes_Out_OutgoingStationChain_route_station_writer
-- name    : Tile.Construction.Passes.Out.OutgoingStationChain.route_station_writer
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:11:49.427637+00:00
-- url     : https://prove2.me/theorems/0bb17b38-6db4-44d5-bccb-e9aa50aea636
-- title:
--   Lemma route_station_writer (Passes.Out.OutgoingStationChain)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Out.OutgoingStationChain.route_station_writer` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Out.OutgoingStationChain`). Source docstring: **Route after the stations.** A registered route occurrence whose piece is entered (at index zero, not as a stage entry) only by a join from the completed last station column has actual earlier registrations of every index of every station column, in its frame. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/OutgoingStationChain.lean#L89

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem route_station_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    {L : Nat} (S : StationFamily code hcode hseed L)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (hnot : NotOutStation r.source)
    (notEntry : ∀ r' : Occurrence, r'.source = r.source →
      ¬ IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r'))
    (rjoin : ∀ b : SourcePiece, PieceJoin b r.source → ∃ c : Fin L, c.val + 1 = L ∧ b = S.st c)
    (c' : Fin L) (k : Fin ((S.st c').moves r.frame.turn).length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (w : Occurrence),
      (T.1 a (lt_trans ha hp)).source = .outgoing w ∧
      w.source = S.st c' ∧ w.frame = r.frame ∧ w.index.val = k.val := by sorry

end OutgoingStationChain

end Out

end Passes

end Construction

end Tile
