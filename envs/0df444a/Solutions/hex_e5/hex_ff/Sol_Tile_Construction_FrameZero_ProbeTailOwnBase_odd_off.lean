-- Prove2me | solution 1 for Tile.Construction.FrameZero.ProbeTailOwnBase.odd_off
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-24T17:07:35.896963+00:00
-- url     : https://prove2.me/submissions/cf7050cc-cce4-4449-8909-e8389d979a83

import Definitions.hex_47.hex_f7.Def_Tile_Construction_FrameZero_ProbeTailOwnBase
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Lean.Elab.Tactic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.DeriveFintype
import Std.Data.String.ToNat
import Definitions.hex_52.hex_2a.Def_Tile_Construction_FrameZero_DropSourceInvariants_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.OwnedSpellInjChars
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | done => rfl
  | d0 p =>
      change "Q6SER.D0.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '0', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | d1 p =>
      change "Q6SER.D1.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '1', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | mark p =>
      change "Q6SER.MARK.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'M', 'A', 'R', 'K', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | a i saved p =>
      change "Q6SER.A." ++ toString (i.val + 1) ++ "." ++ bitSpell saved ++ ".p" ++
          bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'A', '.'] ++ natChars (i.val + 1) ++ ['.'] ++
          boolChars saved ++ ['.', 'p'] ++ bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitSpell_eq, bitsCode_eq]
      rfl
  | b i p =>
      change "Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', '.'] ++ natChars (i.val + 1) ++ ['.', '0', '.', 'p'] ++
          bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitsCode_eq]
      rfl
  | body p =>
      change "Q6SER.BODY.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', 'O', 'D', 'Y', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | probe p =>
      change "Q6SER.P.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'P', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | ending p =>
      change "Q6SER.E.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'E', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  rfl

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  ((
      
          ((repeat rewrite [String.ofList_append]);
           (repeat rewrite [paritySpell_eq]);
           (repeat rewrite [bitSpell_eq]);
           (repeat rewrite [stateSpell_eq]);
           (repeat rewrite [sourceName_eq]);
           (repeat rewrite [toString_eq]);
           rfl)))

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | complete => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
station label. Symbolic: recursion on the `downDown` wrapper, constructor cases otherwise;
no label, state or index is enumerated. Each `change` exposes one branch of the recursive
`labelSpell` without generating its equation lemmas. -/
theorem labelSpell_eq : ∀ l : Label, labelSpell l = String.ofList (labelChars l)
  | .north g => northPortSpell_eq g
  | .downDown g => by
      change "z9-down[z9-down[" ++ labelSpell g ++ "]]" =
        String.ofList (['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'])
      rewrite [String.ofList_append, String.ofList_append, labelSpell_eq g]
      rfl
  | .entryRoute => by rfl
  | .guide p s port => guidePortSpell_eq p s port
  | .resetStart p key => by
      change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
          resetKeyChars key ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleIn p s b => by
      change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleOut p s b => by
      change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleEdge p s b i => by
      change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
          "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ','] ++ parityChars p ++
          [','] ++ nameChars s ++ [','] ++ boolChars b ++ [','] ++
          natChars i.val ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markIn p s => by
      change "c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s GuidePort.entrance ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '['] ++
          guidePortChars p s GuidePort.entrance ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markEdge p s i => by
      change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s GuidePort.entrance ++ "," ++
          toString i ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ','] ++
          guidePortChars p s GuidePort.entrance ++ [','] ++ natChars i ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteIn => by rfl
  | .backwriteEdge i => by
      change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ','] ++ natChars i.val ++
          [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteResume => by rfl

end Tile.Construction.Family.OwnedSpellInjChars



end

-- source: Tile.Construction.Prefix.OddFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

/-- String stock membership retains a source-role witness. This makes no
injectivity claim about label spelling or physical tile identity. -/
theorem mem_stringFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stringFamily.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3) (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece true s b ∧ physicalSpell a = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨i, rfl⟩
    rcases (mem_stationFamily_stock_iff (stationTile i)).mp
        (Tile.Construction.Family.Family.gen_mem_stock stationFamily i) with ⟨s, b, q, hmem⟩
    exact ⟨s, b, q, stationTile i, hmem, rfl⟩
  · rintro ⟨s, b, q, a, hmem, rfl⟩
    obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp
      ((mem_stationFamily_stock_iff a).mpr ⟨s, b, q, hmem⟩)
    exact ⟨i, by
      change physicalSpell (stationFamily.gen i) = physicalSpell a
      exact congrArg physicalSpell hi⟩

end Tile.Construction.Prefix.OddFamily



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnBase
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnBase

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnFibre (ClassShaped)

/-- The PROBE heads are the grammar heads: the one comparison of the literal list with its
grammar. -/
theorem HProbe_toList : HProbe.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.HProbeL := by
  decide +kernel

theorem HP5c_eq_lit : HP5c = HP5cL := by decide +kernel

/-- The character lists of the class heads are `HP5c`. -/
theorem HP5c_eq : HP5.map String.toList = HP5c := by
  rw [HP5, List.map_append, HProbe_toList, HP5c]

/-- The character list of a class head is in `HP5c`. -/
theorem mem_HP5c {s : String} (hs : s ∈ HP5) : s.toList ∈ HP5c := by
  rw [← HP5c_eq]
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- A label whose character list no head is a prefix of is outside the class. -/
theorem not_cls_list {ℓ : String} {L : List Char} (hl : ℓ.toList = L)
    (h : HP5c.all (fun c => !c.isPrefixOf L) = true) : ¬ P5Cls ℓ := by
  rintro ⟨hd, hmem, hpre⟩
  have h1 := List.all_eq_true.mp h hd.toList (mem_HP5c hmem)
  rw [hl] at hpre
  rw [List.isPrefixOf_iff_prefix.mpr hpre] at h1
  simp at h1

/-- The same for a label given by its character list. -/
theorem not_cls_ofList {L : List Char} (h : HP5c.all (fun c => !c.isPrefixOf L) = true) :
    ¬ P5Cls (String.ofList L) :=
  not_cls_list String.toList_ofList h

section Q6SER

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- Every Q6SER state name begins with `Q6SER.`, at the character level. -/
theorem q6_nameChars_stem (s : State) :
    ∃ r : List Char, Tile.Construction.Family.OwnedSpellInjChars.nameChars s = ['Q', '6', 'S', 'E', 'R', '.'] ++
        r := by
  cases s <;> exact ⟨_, rfl⟩

/-- The north ports: the state-name root `Q6SER.` separates. -/
theorem q6_north_off (g : NorthPort) : ¬ P5Cls (labelSpell (.north g)) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := q6_nameChars_stem s
    cases p <;> ((
                    (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                     apply not_cls_ofList
                     dsimp only [Tile.Construction.Family.OwnedSpellInjChars.labelChars,
                         Tile.Construction.Family.OwnedSpellInjChars.northPortChars,
                       Tile.Construction.Family.OwnedSpellInjChars.northBaseChars,
                           Tile.Construction.Family.OwnedSpellInjChars.stateChars,
                       Tile.Construction.Family.OwnedSpellInjChars.transitionChars,
                           Tile.Construction.Family.OwnedSpellInjChars.guidePortChars,
                       Tile.Construction.Family.OwnedSpellInjChars.resetKeyChars]
                     rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit, hr]
                     rfl)))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    obtain ⟨r, hr⟩ := q6_nameChars_stem c
    cases p <;> ((
                    (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                     apply not_cls_ofList
                     dsimp only [Tile.Construction.Family.OwnedSpellInjChars.labelChars,
                         Tile.Construction.Family.OwnedSpellInjChars.northPortChars,
                       Tile.Construction.Family.OwnedSpellInjChars.northBaseChars,
                           Tile.Construction.Family.OwnedSpellInjChars.stateChars,
                       Tile.Construction.Family.OwnedSpellInjChars.transitionChars,
                           Tile.Construction.Family.OwnedSpellInjChars.guidePortChars,
                       Tile.Construction.Family.OwnedSpellInjChars.resetKeyChars]
                     rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit, hr]
                     rfl)))

/-- The guide, reset-start, double-store and seal-mark ports: the state-name root separates. -/
theorem q6_state_off (p : Parity) (s : State) :
    (∀ port, ¬ P5Cls (labelSpell (.guide p s port))) ∧
    ¬ P5Cls (labelSpell (.resetStart p (.dormant s))) ∧
    (∀ b, ¬ P5Cls (labelSpell (.doubleIn p s b))) ∧
    (∀ b, ¬ P5Cls (labelSpell (.doubleOut p s b))) ∧
    (∀ b i, ¬ P5Cls (labelSpell (.doubleEdge p s b i))) ∧
    ¬ P5Cls (labelSpell (.markIn p s)) ∧
    (∀ i, ¬ P5Cls (labelSpell (.markEdge p s i))) := by
  obtain ⟨r, hr⟩ := q6_nameChars_stem s
  refine ⟨fun port => ?_, ?_, fun b => ?_, fun b => ?_, fun b i => ?_, ?_, fun i => ?_⟩
  · cases p <;> cases port <;> ((
                                   (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                                    apply not_cls_ofList
                                    dsimp only [Tile.Construction.Family.OwnedSpellInjChars.labelChars,
                                        Tile.Construction.Family.OwnedSpellInjChars.northPortChars,
                                      Tile.Construction.Family.OwnedSpellInjChars.northBaseChars,
                                          Tile.Construction.Family.OwnedSpellInjChars.stateChars,
                                      Tile.Construction.Family.OwnedSpellInjChars.transitionChars,
                                          Tile.Construction.Family.OwnedSpellInjChars.guidePortChars,
                                      Tile.Construction.Family.OwnedSpellInjChars.resetKeyChars]
                                    rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit, hr]
                                    rfl)))
  all_goals (cases p <;> ((
                             (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                              apply not_cls_ofList
                              dsimp only [Tile.Construction.Family.OwnedSpellInjChars.labelChars,
                                  Tile.Construction.Family.OwnedSpellInjChars.northPortChars,
                                Tile.Construction.Family.OwnedSpellInjChars.northBaseChars,
                                    Tile.Construction.Family.OwnedSpellInjChars.stateChars,
                                Tile.Construction.Family.OwnedSpellInjChars.transitionChars,
                                    Tile.Construction.Family.OwnedSpellInjChars.guidePortChars,
                                Tile.Construction.Family.OwnedSpellInjChars.resetKeyChars]
                              rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit, hr]
                              rfl))))

/-- **No Q6SER typed label is in the P5 class**, at either parity: the state-name root
`Q6SER.` (or a private Q6SER namespace) separates. -/
theorem q6_label_off (l : Label) : ¬ P5Cls (labelSpell l) := by
  cases l with
  | north g => exact q6_north_off g
  | downDown g => ((
                      (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                       exact not_cls_ofList (by rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit]; rfl))))
  | entryRoute => ((
                      (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                       exact not_cls_ofList (by rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit]; rfl))))
  | guide p s port => exact (q6_state_off p s).1 port
  | resetStart p key =>
    cases key with
    | complete => cases p <;> ((
                                  (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                                   exact not_cls_ofList (by rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit]; rfl))))
    | dormant s => exact (q6_state_off p s).2.1
  | doubleIn p s b => exact (q6_state_off p s).2.2.1 b
  | doubleOut p s b => exact (q6_state_off p s).2.2.2.1 b
  | doubleEdge p s b i => exact (q6_state_off p s).2.2.2.2.1 b i
  | markIn p s => exact (q6_state_off p s).2.2.2.2.2.1
  | markEdge p s i => exact (q6_state_off p s).2.2.2.2.2.2 i
  | backwriteIn | backwriteResume => ((
                                         (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                                          exact not_cls_ofList (by rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit]; rfl))))
  | backwriteEdge i => ((
                           (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                            exact not_cls_ofList (by rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit]; rfl))))

end Q6SER

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem odd_off_proof : Off Tile.Construction.Prefix.OddFamily.stringFamily := by
  intro τ hτ e l h
  obtain ⟨s, b, q, a, -, rfl⟩ := (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff
      τ).mp hτ
  change (a e).map Tile.Construction.Prefix.Spelling.labelSpell = some l at h
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact q6_label_off m

section WorkingReset

open Tile.Construction.Prefix.WorkingReset

end WorkingReset

section Even

open Tile.Construction.Prefix.EvenStation

end Even

end Tile.Construction.FrameZero.ProbeTailOwnBase



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.FrameZero in
open Tile.Construction.FrameZero.ProbeTailOwnBase in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Family.ProbeTailOwnStrings in
open Tile.Construction.FrameZero.ProbeTailOwnClass in
open Tile.Construction.FrameZero.ProbeTailOwnFibre (ClassShaped) in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Prefix.DropSource in
theorem solution :
    Off Tile.Construction.Prefix.OddFamily.stringFamily :=
  @Tile.Construction.FrameZero.ProbeTailOwnBase.odd_off_proof
end
