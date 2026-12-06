-- Prove2me | Theorems.hex_14.hex_7e.Thm_Tile_Construction_Prefix_StoreComposition_store_routeOK
-- name    : Tile.Construction.Prefix.StoreComposition.store_routeOK
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:32:11.240357+00:00
-- url     : https://prove2.me/theorems/147e1a18-4dc7-4794-a353-6dae98af84d0
-- title:
--   Lemma store_routeOK (Prefix.StoreComposition)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.StoreComposition.store_routeOK` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.StoreComposition`). Source docstring: The complete store schedule has RouteOK. `store_source_schedule` identifies this explicit list with the entire original shifted/native store list, without any added premise. Exact occupied prefixes and the last native returnPort are retained; no outgoing continuation from returnPort is asserted. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StoreComposition.lean#L133

import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_f4.hex_3f.Def_Tile_Construction_Prefix_StoreSchedule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

theorem store_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hinitial : ∀ k,0<S.glue.strength (initialPort s b (initialTarget k)))
    (hnorth : ∀ j,0<S.glue.strength (northPort s b j))
    (hbridge : ∀ out,0<S.glue.strength (bridgePort s b out))
    (hterminal : ∀ k,0<S.glue.strength (terminalBodyPort s b k)) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (initialRoles.map (initialCell s b) ++
        (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
        [bridgeCell s b] ++ terminalRoles.map (terminalCell s b)) := by sorry

end StoreComposition

end Prefix

end Construction

end Tile
