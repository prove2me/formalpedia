-- Prove2me | solution 1 for Tile.Construction.Return.WinnerReturnForced.routeA
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:53:05.816384+00:00
-- url     : https://prove2.me/submissions/dd106afa-9317-4c9f-83ee-8c02b7bd0ae1

import Definitions.hex_bf.hex_b5.Def_Tile_Construction_Return_WinnerReturnForced
import Definitions.hex_d5.hex_05.Def_Tile_Checker_FiniteSingletonRoute
import Definitions.hex_43.hex_d2.Def_Tile_Checker_FiniteSingletonRouteTranslation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum.Result

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.FiniteSingletonRouteTranslation
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Translation preserves the local cut certificate, including occupancy tests. -/
theorem LocalStepOK.translate
    {S : System d Label} {index : PortIndex d Label}
    {occupied : Finset (Position d)} {row : SingletonRow d Label}
    (h : LocalStepOK S index occupied row) (v : Position d) :
    LocalStepOK S index (occupied.image (Position.translate v))
      ⟨translateMove v row.current, row.out, translateMove v row.next⟩ := by
  refine ⟨?_, ?_, h.2.2.1, ?_⟩
  · simpa [translateMove, route_nbr_translate] using congrArg (Position.translate v) h.1
  · simpa [translateMove, Finset.mem_image, (Position.translate_injective v).eq_iff] using h.2.1
  · intro out hout
    rcases h.2.2.2 out hout with hocc | hempty
    · left
      simpa only [translateMove, route_nbr_translate] using
        Finset.mem_image_of_mem (Position.translate v) hocc
    · exact Or.inr hempty

/-- The same finite template proves every translated station, independent of
its suffix length and of any unrelated occupied cells. -/
theorem RouteOK.translate
    {S : System d Label} {index : PortIndex d Label}
    (route : List (PhysicalMove (d := d) (Label := Label)))
    (occupied : Finset (Position d))
    (h : RouteOK S index occupied route) (v : Position d) :
    RouteOK S index (occupied.image (Position.translate v))
      (route.map (translateMove v)) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next rest =>
          obtain ⟨⟨out, hlocal⟩, hrest⟩ := h
          refine ⟨⟨out, hlocal.translate v⟩, ?_⟩
          simpa [Finset.image_insert, translateMove] using
            ih (insert current.1 occupied) hrest

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem portIndex_lookup (key : PortKey 3 Label) :
    portIndex.lookup key = portFiber key := by
  unfold PortIndex.lookup
  exact if_pos (show key ∈ portIndex.keys from Finset.mem_univ key)

theorem receivers_eq (S : System 3 Label) (hphysics : S.glue = physics)
    (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = indexedIncoming S portIndex tile out := by
  unfold receivers indexedIncoming
  rcases h : tile out with _ | label
  · rfl
  · have hpos : 0 < S.glue.strength label := by rw [hphysics]; exact Nat.one_pos
    show portFiber (out.opposite, some label) =
      if 0 < S.glue.strength label then portIndex.lookup (out.opposite, some label) else ∅
    rw [if_pos hpos, portIndex_lookup]

theorem receivers_indices (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = ((receiverIndices tile out).toList.map inventoryTileAt).toFinset := by
  unfold receivers receiverIndices
  rcases h : tile out with _ | label
  · simp
  · rfl

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

theorem cellPos_injective : Function.Injective cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cellPos_zero, cellPos_one, cellPos_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem cellPos_nbr (c : Cell) (d : Direction 3) : nbr (cellPos c) d = cellPos (cellNbr c d) := by
  rcases d with ⟨axis, sign⟩
  funext i
  fin_cases axis <;> fin_cases i <;>
    simp [nbr, Position.translate_apply, Direction.step, Pi.single_apply, cellNbr, cellStep,
      cellPos, pos] <;> ring

theorem mem_cellPos_toFinset (occupied : List Cell) (c : Cell) :
    cellPos c ∈ (occupied.map cellPos).toFinset ↔ c ∈ occupied := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', heq⟩
    rwa [← cellPos_injective heq]
  · intro h
    exact ⟨c, h, rfl⟩

/-- **Soundness of the kernel route check**: it is the whole-stock receiver
certificate `RouteOK` of the decoded route with the decoded blockers. -/
theorem rawRouteCheck_sound (S : System 3 Label) (hphysics : S.glue = physics)
    (route : List Entry) (occupied : List Cell)
    (h : rawRouteCheck occupied route = true) :
    RouteOK S portIndex (occupied.map cellPos).toFinset (route.map decodeEntry) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hstep, hfree⟩, hrecv⟩, hall⟩, hrest⟩ := h
      simp only [List.map_cons, RouteOK]
      refine ⟨⟨cellDir current.cell next.cell, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show nbr (cellPos current.cell) _ = cellPos next.cell
        rw [cellPos_nbr, hstep]
      · show cellPos next.cell ∉ (occupied.map cellPos).toFinset
        rw [mem_cellPos_toFinset]
        exact hfree
      · show indexedIncoming S portIndex (inventoryTileAt current.row) _ =
          {inventoryTileAt next.row}
        rw [← receivers_eq S hphysics, receivers_indices, hrecv]
        simp
      · intro d hd
        have hh := List.all_eq_true.mp hall d (mem_directions d)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
        rcases hh with (hh | hh) | hh
        · exact absurd hh hd
        · left
          show nbr (cellPos current.cell) d ∈ _
          rw [cellPos_nbr, mem_cellPos_toFinset]
          exact hh
        · right
          show indexedIncoming S portIndex (inventoryTileAt current.row) d = ∅
          rw [← receivers_eq S hphysics, receivers_indices, hh]
          simp
      · have hnext := ih (current.cell :: occupied) hrest
        simp only [List.map_cons, List.toFinset_cons] at hnext
        exact hnext

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

theorem atE_cell (v : Cell) (e : Entry) : (atE v e).cell = addCell v e.cell := (rfl)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem decode_atE (v : Cell) (e : Entry) :
    decodeEntry (atE v e) = translateMove (cellPos v) (decodeEntry e) := by
  show (cellPos (atE v e).cell, inventoryTileAt (atE v e).row) =
    (Position.translate (cellPos v) (cellPos e.cell), inventoryTileAt e.row)
  rw [atE_cell, cellPos_addCell]
  rfl

theorem bAnchor_eq_aAnchor (m : ℕ) : bAnchor (m : ℤ) = aAnchor m 0 := by
  simp [aAnchor, bAnchor]

open Tile.Geometry.Segments (polyline)

/-- **The installed templates are their rules**: the one comparison with the generated entries
(cells of the seven templates, the RET_START rows, the claim and C' entry cells, and the first
entries of the four continuation templates), as one Boolean of equality tests. -/
theorem templates_rule_check :
    (startT.map Entry.cell == polyline startCorners && startT.map Entry.row == startRows &&
      ainFork.map Entry.cell == polyline ainCorners &&
      acontT.map Entry.cell == polyline acontCorners &&
      astopT.map Entry.cell == polyline astopCorners &&
      binFork.map Entry.cell == polyline binCorners &&
      bcontT.map Entry.cell == polyline bcontCorners &&
      bstopT.map Entry.cell == polyline bstopCorners &&
      claimEntry.cell == ((49, 39, 0) : Cell) && cprimeIn.cell == ((-3, -4, 12) : Cell) &&
      acontT.head? == some (atE (32, 0, 0) aContExit) && astopT.head? == some aStopExit &&
      bcontT.head? == some (atE (0, 17, 0) bContExit) && bstopT.head? == some bStopExit) =
      true := by
  decide +kernel

/-- The rule comparison as propositions. -/
theorem templates_rule :
    startT.map Entry.cell = polyline startCorners ∧ startT.map Entry.row = startRows ∧
    ainFork.map Entry.cell = polyline ainCorners ∧
    acontT.map Entry.cell = polyline acontCorners ∧
    astopT.map Entry.cell = polyline astopCorners ∧
    binFork.map Entry.cell = polyline binCorners ∧
    bcontT.map Entry.cell = polyline bcontCorners ∧
    bstopT.map Entry.cell = polyline bstopCorners ∧
    claimEntry.cell = (49, 39, 0) ∧ cprimeIn.cell = (-3, -4, 12) ∧
    acontT.head? = some (atE (32, 0, 0) aContExit) ∧ astopT.head? = some aStopExit ∧
    bcontT.head? = some (atE (0, 17, 0) bContExit) ∧ bstopT.head? = some bStopExit := by
  have h := templates_rule_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem ainFork_cells : ainFork.map Entry.cell = polyline ainCorners := templates_rule.2.2.1

theorem binFork_cells : binFork.map Entry.cell = polyline binCorners :=
  templates_rule.2.2.2.2.2.1

/-- **Weakening of a route certificate.**  A certificate from the occupied set
`occ` stays valid from a larger set `occ'` as long as no later route cell is in
`occ'` without being in `occ`. -/
theorem routeOK_mono (S : System 3 Label) :
    ∀ (r : List (Position 3 × PhysicalTile)) (occ occ' : Finset (Position 3)),
      RouteOK S portIndex occ r → occ ⊆ occ' → (∀ x ∈ r.tail, x.1 ∈ occ' → x.1 ∈ occ) →
      RouteOK S portIndex occ' r
  | [], _, _, _, _, _ => trivial
  | [_], _, _, _, _, _ => trivial
  | cur :: nxt :: rest, occ, occ', h, hsub, hfresh => by
      obtain ⟨⟨out, h1, h2, h3, h4⟩, hr⟩ := h
      refine ⟨⟨out, h1, fun hm => h2 (hfresh nxt (by simp) hm), h3,
        fun d hd => (h4 d hd).imp_left (fun h => hsub h)⟩,
        routeOK_mono S (nxt :: rest) (insert cur.1 occ) (insert cur.1 occ') hr
          (Finset.insert_subset_insert _ hsub) ?_⟩
      intro x hx hmem
      rw [Finset.mem_insert] at hmem ⊢
      rcases hmem with h | h
      · exact Or.inl h
      · exact Or.inr (hfresh x (List.mem_cons_of_mem _ hx) h)

/-- **Gluing two route certificates** at the handoff move `h`: the first piece
is checked up to `h`, the rest from `h` with the first piece's cells occupied. -/
theorem routeOK_append (S : System 3 Label) :
    ∀ (p : List (Position 3 × PhysicalTile)) (h : Position 3 × PhysicalTile)
      (rest : List (Position 3 × PhysicalTile)) (occ : Finset (Position 3)),
      RouteOK S portIndex occ (p ++ [h]) → RouteOK S portIndex (occ ∪ cellsOf p) (h :: rest) →
      RouteOK S portIndex occ (p ++ h :: rest)
  | [], h, rest, occ, _, h2 => by
      have e : occ ∪ cellsOf [] = occ := by simp [cellsOf]
      rw [e] at h2
      exact h2
  | [a], h, rest, occ, h1, h2 => by
      have h1' : RouteOK S portIndex occ [a, h] := h1
      obtain ⟨hs, -⟩ := h1'
      show RouteOK S portIndex occ (a :: h :: rest)
      refine ⟨hs, ?_⟩
      have e : occ ∪ cellsOf [a] = insert a.1 occ := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        tauto
      rw [e] at h2
      exact h2
  | a :: b :: p, h, rest, occ, h1, h2 => by
      have h1' : RouteOK S portIndex occ (a :: b :: (p ++ [h])) := h1
      obtain ⟨hs, hr⟩ := h1'
      show RouteOK S portIndex occ (a :: b :: (p ++ h :: rest))
      refine ⟨hs, ?_⟩
      have e : insert a.1 occ ∪ cellsOf (b :: p) = occ ∪ cellsOf (a :: b :: p) := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.mem_cons]
        tauto
      have := routeOK_append S (b :: p) h rest (insert a.1 occ) hr (by rw [e]; exact h2)
      exact this

theorem Fresh.next {occ : Finset (Position 3)} {p : List (Position 3 × PhysicalTile)}
    {h : Position 3 × PhysicalTile} {rest : List (Position 3 × PhysicalTile)}
    (hF : Fresh occ (p ++ h :: rest)) : Fresh (occ ∪ cellsOf p) (h :: rest) := by
  obtain ⟨hnd, hocc⟩ := hF
  rw [List.map_append, List.nodup_append] at hnd
  refine ⟨hnd.2.1, fun x hx hm => ?_⟩
  rw [Finset.mem_union] at hm
  rcases hm with hm | hm
  · exact hocc x (List.mem_append_right _ hx) hm
  · rw [cellsOf, List.mem_toFinset] at hm
    exact hnd.2.2 _ hm _ (List.mem_map_of_mem hx) rfl

theorem mono_of_fresh (S : System 3 Label) {loc occ : Finset (Position 3)}
    {r : List (Position 3 × PhysicalTile)} (h : RouteOK S portIndex loc r) (hsub : loc ⊆ occ)
    (hF : Fresh occ r) : RouteOK S portIndex occ r :=
  routeOK_mono S r loc occ h hsub (fun x hx hm => absurd hm (hF.2 x (List.mem_of_mem_tail hx)))

/-- One step of the descent: a locally checked piece `p` handing off to `h`,
followed by a certified rest. -/
theorem route_step (S : System 3 Label) {occ loc : Finset (Position 3)}
    {p : List (Position 3 × PhysicalTile)} {h : Position 3 × PhysicalTile}
    {rest : List (Position 3 × PhysicalTile)}
    (hF : Fresh occ (p ++ h :: rest)) (hloc : RouteOK S portIndex loc (p ++ [h]))
    (hsub : loc ⊆ occ) (hnext : RouteOK S portIndex (occ ∪ cellsOf p) (h :: rest)) :
    RouteOK S portIndex occ (p ++ h :: rest) := by
  refine routeOK_append S p h rest occ (routeOK_mono S _ loc occ hloc hsub ?_) hnext
  intro x hx hm
  have hx' : x ∈ p ++ h :: rest := by
    have := List.mem_of_mem_tail hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at this ⊢
    tauto
  exact absurd hm (hF.2 x hx')

theorem mv_append (a b : List Entry) : mv (a ++ b) = mv a ++ mv b := List.map_append

theorem mv_atL_snoc (v : Cell) (L : List Entry) (e : Entry) :
    mv (atL v (L ++ [e])) = mv (atL v L) ++ [decodeEntry (atE v e)] := by
  simp [mv, atL]

/-- **A kernel-checked template, translated to an anchor**, is a route
certificate from its translated blockers. -/
theorem local_at (S : System 3 Label) (hphysics : S.glue = physics) (v : Cell)
    (blk : List Cell) (L : List Entry) (h : rawRouteCheck blk L = true) :
    RouteOK S portIndex ((blk.map fun c => cellPos (addCell v c)).toFinset) (mv (atL v L)) := by
  have h1 := RouteOK.translate _ _ (rawRouteCheck_sound S hphysics L blk h) (cellPos v)
  have e1 : ((blk.map cellPos).toFinset).image (Position.translate (cellPos v)) =
      (blk.map fun c => cellPos (addCell v c)).toFinset := by
    ext p
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, cellPos_addCell v c⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, (cellPos_addCell v c).symm⟩
  have e2 : (L.map decodeEntry).map (translateMove (cellPos v)) = mv (atL v L) := by
    simp [mv, atL, List.map_map, Function.comp_def, decode_atE]
  rw [e1, e2] at h1
  exact h1

theorem mem_cellsOf_atL {v : Cell} {L : List Entry} {c : Cell} (hc : c ∈ L.map Entry.cell) :
    cellPos (addCell v c) ∈ cellsOf (mv (atL v L)) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  rw [cellsOf, List.mem_toFinset]
  show _ ∈ ((L.map (atE v)).map decodeEntry).map Prod.fst
  exact List.mem_map.mpr ⟨decodeEntry (atE v e),
    List.mem_map.mpr ⟨atE v e, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩

theorem chk_aPeriod (final : Bool) :
    rawRouteCheck [forkAPrev, aReader final] (aPeriod ++ [aExit final]) = true := by
  cases final <;> decide +kernel

theorem chk_mid (final : Bool) :
    rawRouteCheck [forkA, bReader final] (astopT ++ binFork ++ [bExit final]) = true := by
  cases final <;> decide +kernel

theorem chk_bPeriod (final : Bool) :
    rawRouteCheck [forkBPrev, bReader final] (bPeriod ++ [bExit final]) = true := by
  cases final <;> decide +kernel

theorem chk_end : rawRouteCheck [forkB] (bstopT ++ [cprimeIn]) = true := by
  decide +kernel

theorem eq_cons_of_head {L : List Entry} {a : Entry} (h : L.head? = some a) :
    L = a :: L.tail := by
  cases L with
  | nil => simp at h
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [h, List.tail_cons]

theorem chk_heads :
    acontT = atE (32, 0, 0) aContExit :: acontT.tail ∧
    astopT = aStopExit :: astopT.tail ∧
    bcontT = atE (0, 17, 0) bContExit :: bcontT.tail ∧
    bstopT = bStopExit :: bstopT.tail ∧
    forkA ∈ ainFork.map Entry.cell ∧ forkB ∈ binFork.map Entry.cell := by
  have hf : forkA ∈ polyline ainCorners ∧ forkB ∈ polyline binCorners := by
    decide +kernel
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4⟩ := templates_rule
  rw [ainFork_cells, binFork_cells]
  exact ⟨eq_cons_of_head h1, eq_cons_of_head h2, eq_cons_of_head h3, eq_cons_of_head h4,
    hf.1, hf.2⟩

theorem atE_atE (u v : Cell) (e : Entry) : atE u (atE v e) = atE (addCell u v) e := by
  simp only [atE, addCell, add_assoc]

theorem atE_bAnchor_zero (e : Entry) : atE (bAnchor ((0 : ℕ) : ℤ)) e = e := by
  simp [atE, bAnchor]

theorem aAnchor_step (m i : ℕ) : addCell (aAnchor m i) (32, 0, 0) =
    aAnchor m ((i + 1 : ℕ) : ℤ) := by
  ext <;> simp [addCell, aAnchor, Nat.cast_add, Nat.cast_one]; ring

theorem bAnchor_step (g : ℕ) : addCell (bAnchor g) (0, 17, 0) = bAnchor ((g + 1 : ℕ) : ℤ) := by
  ext <;> simp [addCell, bAnchor, Nat.cast_add, Nat.cast_one]; ring

theorem forkA_succ (m i : ℕ) :
    addCell (aAnchor m i) forkAPrev = addCell (aAnchor m ((i + 1 : ℕ) : ℤ)) forkA := by
  ext <;> simp [addCell, aAnchor, forkA, forkAPrev, Nat.cast_add, Nat.cast_one]; ring

theorem forkB_succ (g : ℕ) :
    addCell (bAnchor g) forkBPrev = addCell (bAnchor ((g + 1 : ℕ) : ℤ)) forkB := by
  ext <;> simp [addCell, bAnchor, forkB, forkBPrev, Nat.cast_add, Nat.cast_one]; ring

theorem RB_zero : RB 0 = mv bstopT ++ [decodeEntry cprimeIn] := by simp [RB, bTail]

theorem RB_succ (g : ℕ) : RB (g + 1) = mv (atL (bAnchor g) bPeriod) ++ RB g := by
  simp [RB, bTail, mv_append, List.append_assoc]

theorem RA_zero (m : ℕ) : RA m 0 = RM m := by simp [RA, aTail, mv]

theorem RA_succ (m i : ℕ) : RA m (i + 1) = mv (atL (aAnchor m i) aPeriod) ++ RA m i := by
  simp [RA, aTail, mv_append, List.append_assoc]

theorem RB_head_zero :
    ∃ rest, RB 0 = decodeEntry (atE (bAnchor ((0 : ℕ) : ℤ)) (bExit true)) :: rest := by
  refine ⟨mv bstopT.tail ++ [decodeEntry cprimeIn], ?_⟩
  rw [RB_zero, atE_bAnchor_zero, bExit, if_pos rfl]
  conv_lhs => rw [chk_heads.2.2.2.1]
  rfl

theorem RB_head_succ (g : ℕ) :
    ∃ rest, RB (g + 1) = decodeEntry (atE (bAnchor ((g + 1 : ℕ) : ℤ)) (bExit false)) :: rest := by
  refine ⟨mv (atL (bAnchor g) bcontT.tail) ++ mv (atL (bAnchor g) binFork) ++ RB g, ?_⟩
  rw [RB_succ, bPeriod, bExit, if_neg Bool.false_ne_true, ← bAnchor_step, ← atE_atE]
  conv_lhs => rw [chk_heads.2.2.1]
  simp [mv, atL, List.append_assoc]

theorem RM_head (m : ℕ) :
    ∃ rest, RM m = decodeEntry (atE (aAnchor m 0) (aExit true)) :: rest := by
  refine ⟨mv (atL (bAnchor m) (astopT.tail ++ binFork)) ++ RB m, ?_⟩
  rw [RM, aExit, if_pos rfl, ← bAnchor_eq_aAnchor]
  conv_lhs => rw [chk_heads.2.1]
  simp [mv, atL]

theorem RA_head_succ (m i : ℕ) :
    ∃ rest, RA m (i + 1) = decodeEntry (atE (aAnchor m ((i + 1 : ℕ) : ℤ)) (aExit false)) ::
        rest := by
  refine ⟨mv (atL (aAnchor m i) acontT.tail) ++ mv (atL (aAnchor m i) ainFork) ++ RA m i, ?_⟩
  rw [RA_succ, aPeriod, aExit, if_neg Bool.false_ne_true, ← aAnchor_step, ← atE_atE]
  conv_lhs => rw [chk_heads.1]
  simp [mv, atL, List.append_assoc]

theorem RA_head (m : ℕ) : ∀ i : ℕ,
    ∃ rest, RA m i = decodeEntry (atE (aAnchor m i) (aExit (decide (i = 0)))) :: rest
  | 0 => by
      obtain ⟨rest, h⟩ := RM_head m
      exact ⟨rest, by rw [RA_zero, h]; rfl⟩
  | i + 1 => by
      obtain ⟨rest, h⟩ := RA_head_succ m i
      exact ⟨rest, by rw [h]; rfl⟩

theorem RB_head : ∀ g : ℕ,
    ∃ rest, RB g = decodeEntry (atE (bAnchor g) (bExit (decide (g = 0)))) :: rest
  | 0 => RB_head_zero
  | g + 1 => by
      obtain ⟨rest, h⟩ := RB_head_succ g
      exact ⟨rest, by rw [h]; rfl⟩

theorem subset_pair {v : Cell} {c₁ c₂ : Cell} {occ : Finset (Position 3)}
    (h₁ : cellPos (addCell v c₁) ∈ occ) (h₂ : cellPos (addCell v c₂) ∈ occ) :
    ([c₁, c₂].map fun c => cellPos (addCell v c)).toFinset ⊆ occ := by
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h₁
  · exact h₂

/-- **Route B and the C' entry**: from the fork of `b_g`, the B periods at
`b_(g-1) … b_0` and BSTOP are certified whenever the fork of `b_g` and the
readers of `b_(g-1) … b_0` are occupied. -/
theorem routeB (S : System 3 Label) (hphysics : S.glue = physics) :
    ∀ (g : ℕ) (occ : Finset (Position 3)), Fresh occ (RB g) →
      cellPos (addCell (bAnchor g) forkB) ∈ occ →
      (∀ j : ℕ, 1 ≤ j → j < g → cellPos (addCell (bAnchor j) sbCell) ∈ occ) →
      cellPos cbCell ∈ occ → RouteOK S portIndex occ (RB g)
  | 0, occ, hF, hfork, _, _ => by
      rw [RB_zero] at hF ⊢
      have h := rawRouteCheck_sound S hphysics _ _ chk_end
      rw [List.map_append] at h
      refine mono_of_fresh S h ?_ hF
      intro p hp
      simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rw [hp]
      simpa [addCell, bAnchor] using hfork
  | g + 1, occ, hF, hfork, hsb, hcb => by
      obtain ⟨rest, hhead⟩ := RB_head g
      have hloc := local_at S hphysics (bAnchor g) _ _ (chk_bPeriod (decide (g = 0)))
      rw [mv_atL_snoc] at hloc
      rw [RB_succ, hhead] at hF ⊢
      refine route_step S hF hloc (subset_pair ?_ ?_) ?_
      · rw [forkB_succ]; exact hfork
      · rcases Nat.eq_zero_or_pos g with h0 | hpos
        · subst h0
          simpa [bReader, addCell, bAnchor] using hcb
        · have hne : decide (g = 0) = false := by simp; omega
          rw [hne, bReader, if_neg Bool.false_ne_true]
          exact hsb g hpos (by omega)
      · rw [← hhead]
        refine routeB S hphysics g _ (by rw [hhead]; exact hF.next) ?_ ?_ ?_
        · exact Finset.mem_union_right _ (mem_cellsOf_atL (by
            rw [bPeriod, List.map_append]; exact List.mem_append_right _ chk_heads.2.2.2.2.2))
        · intro j h1 h2
          exact Finset.mem_union_left _ (hsb j h1 (by omega))
        · exact Finset.mem_union_left _ hcb

/-- **ASTOP and route B.** -/
theorem routeM (S : System 3 Label) (hphysics : S.glue = physics) (m : ℕ)
    (occ : Finset (Position 3)) (hF : Fresh occ (RM m))
    (hfork : cellPos (addCell (aAnchor m 0) forkA) ∈ occ)
    (hsb : ∀ j : ℕ, 1 ≤ j → j ≤ m → cellPos (addCell (bAnchor j) sbCell) ∈ occ)
    (hcb : cellPos cbCell ∈ occ) : RouteOK S portIndex occ (RM m) := by
  obtain ⟨rest, hhead⟩ := RB_head m
  have hloc := local_at S hphysics (bAnchor m) _ _ (chk_mid (decide (m = 0)))
  rw [mv_atL_snoc] at hloc
  rw [RM, hhead] at hF ⊢
  refine route_step S hF hloc (subset_pair ?_ ?_) ?_
  · rw [bAnchor_eq_aAnchor]; exact hfork
  · rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simpa [bReader, addCell, bAnchor] using hcb
    · have hne : decide (m = 0) = false := by simp; omega
      rw [hne, bReader, if_neg Bool.false_ne_true]
      exact hsb m hpos le_rfl
  · rw [← hhead]
    refine routeB S hphysics m _ (by rw [hhead]; exact hF.next) ?_ ?_ ?_
    · exact Finset.mem_union_right _ (mem_cellsOf_atL (by
        rw [List.map_append]; exact List.mem_append_right _ chk_heads.2.2.2.2.2))
    · intro j h1 h2
      exact Finset.mem_union_left _ (hsb j h1 (by omega))
    · exact Finset.mem_union_left _ hcb

/-- **Route A, ASTOP and route B.** -/
theorem routeA_proof (S : System 3 Label) (hphysics : S.glue = physics) (m : ℕ) :
    ∀ (i : ℕ) (occ : Finset (Position 3)), Fresh occ (RA m i) →
      cellPos (addCell (aAnchor m i) forkA) ∈ occ →
      (∀ j : ℕ, 1 ≤ j → j < i → cellPos (addCell (aAnchor m j) saCell) ∈ occ) →
      cellPos (addCell (aAnchor m 0) caCell) ∈ occ →
      (∀ j : ℕ, 1 ≤ j → j ≤ m → cellPos (addCell (bAnchor j) sbCell) ∈ occ) →
      cellPos cbCell ∈ occ → RouteOK S portIndex occ (RA m i)
  | 0, occ, hF, hfork, _, _, hsb, hcb => by
      rw [RA_zero] at hF ⊢
      exact routeM S hphysics m occ hF hfork hsb hcb
  | i + 1, occ, hF, hfork, hsa, hca, hsb, hcb => by
      obtain ⟨rest, hhead⟩ := RA_head m i
      have hloc := local_at S hphysics (aAnchor m i) _ _ (chk_aPeriod (Decidable.decide (i = 0)))
      rw [mv_atL_snoc] at hloc
      rw [RA_succ, hhead] at hF ⊢
      refine route_step S hF hloc (subset_pair ?_ ?_) ?_
      · rw [forkA_succ]; exact hfork
      · rcases Nat.eq_zero_or_pos i with h0 | hpos
        · subst h0
          simpa [aReader] using hca
        · have hne : decide (i = 0) = false := by simp; omega
          rw [hne, aReader, if_neg Bool.false_ne_true]
          exact hsa i hpos (by omega)
      · rw [← hhead]
        refine routeA_proof S hphysics m i _ (by rw [hhead]; exact hF.next) ?_ ?_ ?_ ?_ ?_
        · exact Finset.mem_union_right _ (mem_cellsOf_atL (by
            rw [aPeriod, List.map_append]; exact List.mem_append_right _ chk_heads.2.2.2.2.1))
        · intro j h1 h2
          exact Finset.mem_union_left _ (hsa j h1 (by omega))
        · exact Finset.mem_union_left _ hca
        · intro j h1 h2
          exact Finset.mem_union_left _ (hsb j h1 h2)
        · exact Finset.mem_union_left _ hcb

end Tile.Construction.Return.WinnerReturnForced



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Return in
open Tile.Construction.Return.WinnerReturnForced in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Return.Generated in
open Tile.Geometry.Segments (polyline) in
theorem solution :
    ∀ (S : System 3 Label) (hphysics : S.glue = physics) (m : ℕ),
    ∀ (i : ℕ) (occ : Finset (Position 3)), Fresh occ (RA m i) →
      cellPos (addCell (aAnchor m i) forkA) ∈ occ →
      (∀ j : ℕ, 1 ≤ j → j < i → cellPos (addCell (aAnchor m j) saCell) ∈ occ) →
      cellPos (addCell (aAnchor m 0) caCell) ∈ occ →
      (∀ j : ℕ, 1 ≤ j → j ≤ m → cellPos (addCell (bAnchor j) sbCell) ∈ occ) →
      cellPos cbCell ∈ occ → RouteOK S portIndex occ (RA m i) :=
  @Tile.Construction.Return.WinnerReturnForced.routeA_proof
end
