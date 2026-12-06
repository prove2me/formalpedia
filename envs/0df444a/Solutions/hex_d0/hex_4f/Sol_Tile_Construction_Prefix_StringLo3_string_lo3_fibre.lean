-- Prove2me | solution 1 for Tile.Construction.Prefix.StringLo3.string_lo3_fibre
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:03:14.044811+00:00
-- url     : https://prove2.me/submissions/10ec7607-02a6-4d8e-a939-9a3285e73c6c

import Definitions.hex_f5.hex_dd.Def_Tile_Construction_Prefix_StockProbeLabels_grp
import Definitions.hex_5a.hex_b5.Def_Tile_Construction_Prefix_ResetReceivers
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
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude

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

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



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

-- source: Tile.Construction.Prefix.OddCoverage
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.Spelling

/-- Every raw odd store source occurrence has a semantic role with the same
state/input and the same position and physical tile. -/
theorem rawStore_source_role (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Tile.Construction.Prefix.Store.rawStorePiece true s b) :
    ∃ a : StoreAtom (s,b), rawStoreRoleCell ⟨(s,b),a⟩ = (q,t) := by
  unfold Tile.Construction.Prefix.Store.rawStorePiece at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp only [if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((h | h) | (h | h))
      · exact ⟨.inl .start, h.symm⟩
      · exact ⟨.inl .second, h.symm⟩
      · exact ⟨.inl .bridgeStart, h.symm⟩
      · exact ⟨.inl .northCorner, h.symm⟩
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact ⟨.inr (.inl i),he⟩
  · simp only [if_true, Tile.Construction.Prefix.Store.oddTerminal,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · exact ⟨.inr (.inr .topDrop),h.symm⟩
    · exact ⟨.inr (.inr .lowerTurn),h.symm⟩
    · exact ⟨.inr (.inr .eastZero),h.symm⟩
    · exact ⟨.inr (.inr .eastOne),h.symm⟩
    · exact ⟨.inr (.inr .eastDrop),h.symm⟩
    · exact ⟨.inr (.inr .returnPort),h.symm⟩

end Tile.Construction.Prefix.OddCoverage



end

-- source: Tile.Construction.Prefix.StringLo3
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StringLo3

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.OddCoverage

open Tile.Construction.Prefix.ResetReceivers

theorem wrap_noLo3Zm (s : State) (t : PhysicalTile 3 Label)
    (h : NoLo3Zm t) : NoLo3Zm (wrapNative s t) := by
  intro l hl
  unfold wrapNative at hl
  split_ifs at hl
  · cases ht : t zm <;> simp [ht] at hl
    cases hl
    simp [Lo3Safe]
  · exact h l hl

theorem rawStore_noLo3Zm (s : State) (b : Bool)
    (a : StoreAtom (s,b)) : NoLo3Zm (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  unfold NoLo3Zm
  cases a with
  | inl a =>
    cases a <;>
      simp [rawStoreRoleCell, storeInitialCell, startTile, startSecondTile,
        bridgeStartTile, northCornerTile, northRunTile, tile2, Lo3Safe, zm] <;>
      split_ifs <;> simp [Lo3Safe]
  | inr a =>
    cases a with
    | inl i =>
      simp [rawStoreRoleCell, northRunTile, tile2, Lo3Safe, zm]
      split_ifs <;> simp [Lo3Safe]
    | inr a =>
      cases a <;>
        simp [rawStoreRoleCell, storeTerminalCell, storeTerminalIndex,
          oddTerminal, tile2, Lo3Safe, zm] <;>
        split_ifs <;> simp [Lo3Safe]

theorem shiftedStoreTile_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLo3Zm t) :
    NoLo3Zm (shiftedStoreTile true s b q t) := by
  intro l hl
  unfold shiftedStoreTile at hl
  split_ifs at hl
  · cases hl; simp [Lo3Safe]
  · cases hl; simp [Lo3Safe]
  · exact h l hl

theorem nativeStoreTile_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLo3Zm t) :
    NoLo3Zm (nativeStoreTile true s b q t) := by
  intro l hl
  unfold nativeStoreTile at hl
  split_ifs at hl
  · cases hl; simp [Lo3Safe]
  · exact wrap_noLo3Zm s t h l hl

theorem nativeStore_source_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoLo3Zm (nativeStoreTile true s b q t) := by
  apply nativeStoreTile_noLo3Zm
  obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := Tile.Construction.Prefix.OddCoverage.rawStore_source_role s b q0 t0 hm
  have ht : NoLo3Zm t0 := by
    have hh := rawStore_noLo3Zm s b a
    rw [ha] at hh
    exact hh
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      intro l hl
      simp only [storeBridge, tile2] at hl
      split_ifs at hl <;> cases hl <;> simp [Lo3Safe]
    · rcases he with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noLo3Zm s b q0 t0 ht
  · rcases he with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noLo3Zm s b q0 t0 ht

theorem double_noLo3Zm (s : State) (b : Bool) (i : Fin 30) :
    NoLo3Zm (doubleTile true s b i) := by
  intro l hl
  unfold doubleTile doubleIncoming doubleOutgoing at hl
  split_ifs at hl <;> cases hl <;> simp [Lo3Safe]

theorem shiftedReturnTile_noLo3Zm (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoLo3Zm (shiftedReturnTile true s b i) := by
  intro l hl
  unfold shiftedReturnTile returnTile at hl
  split_ifs at hl <;> cases hl <;> simp [Lo3Safe]

theorem nativeReturnTile_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLo3Zm t) :
    NoLo3Zm (nativeReturnTile true s b q t) := by
  intro l hl
  unfold nativeReturnTile at hl
  split_ifs at hl
  · cases hl; simp [Lo3Safe]
  · exact wrap_noLo3Zm s t h l hl

theorem nativeReturn_source_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoLo3Zm (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noLo3Zm
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      exact shiftedReturnTile_noLo3Zm s b i
    · rcases he with ⟨rfl,rfl⟩
      intro l hl
      simp only [returnBridge, tile2] at hl
      split_ifs at hl <;> cases hl <;> simp [Lo3Safe]
  · rcases he with ⟨rfl,rfl⟩
    exact shiftedReturnTile_noLo3Zm s b i

theorem nativeLo_source_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoLo3Zm (nativeLoTile true s b q t) := by
  have ht : t zm = none := by
    simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [tile2, zm, xm, zp]
  have hn : NoLo3Zm t := by simp [NoLo3Zm, ht]
  intro l hl
  unfold nativeLoTile at hl
  split_ifs at hl <;> first
    | (cases hl; simp [Lo3Safe])
    | exact wrap_noLo3Zm s t hn l hl

theorem marker_noLo3Zm (s : State) (i : Fin 90) :
    NoLo3Zm (markerTile true s i) := by
  intro l hl
  unfold markerTile markerIncoming markerOutgoing at hl
  split_ifs at hl <;> cases hl <;> simp [Lo3Safe]

theorem backwrite_noLo3Zm (i : Fin 534) :
    NoLo3Zm (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro l hl
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing at hl
  split_ifs at hl <;> cases hl <;> simp [Lo3Safe]

theorem guide_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (i : Fin 63) :
    NoLo3Zm (firstGuideTile true s b q
      (guideTile true (step s b).2 i)) := by
  intro l hl
  unfold firstGuideTile guideTile at hl
  split_ifs at hl <;> cases hl <;> simp [Lo3Safe]

theorem fork_noLo3Zm (s : State) (b : Bool) :
    NoLo3Zm (forkTile true s b) := by
  intro l hl
  unfold forkTile at hl
  simp [zm, xm, yp, zp] at hl

theorem native_reader_or_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoLo3Zm t := by
  simp only [nativePiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact nativeStore_source_noLo3Zm s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noLo3Zm s b i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact nativeReturn_source_noLo3Zm s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact nativeLo_source_noLo3Zm s b q0 t0 hm

theorem station_reader_or_noLo3Zm (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoLo3Zm t := by
  simp only [stationPiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_reader_or_noLo3Zm s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noLo3Zm (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noLo3Zm i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noLo3Zm s b _ i
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    exact fork_noLo3Zm s b

theorem safe_lo_spelling_ne (p : Parity) (s' : State) (n : Nat)
    (h : Lo3Safe (.north (.lo p s' n))) (s : State) :
    labelSpell (.north (.lo p s' n)) ≠
      labelSpell (.north (.lo true s 3)) := by
  intro he
  cases p
  · have hc := congrArg (fun a : String => a.toList[29]?) he
    dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell] at hc ⊢
    simpa [String.toList_append] using hc
  · simp only [Lo3Safe] at h
    have hd0 : Nat.toDigits 10 0 = ['0'] := rfl
    have hd1 : Nat.toDigits 10 1 = ['1'] := rfl
    have hd2 : Nat.toDigits 10 2 = ['2'] := rfl
    have hd3 : Nat.toDigits 10 3 = ['3'] := rfl
    interval_cases n <;>
      (have hc := congrArg (fun a : String => a.toList.reverse[3]?) he
       dsimp only [labelSpell, northPortSpell, northBase] at hc ⊢
       simpa [String.toList_append, List.reverse_append, hd0, hd1, hd2, hd3] using hc)

theorem noLo3_spelling_ne (l : Label) (h : Lo3Safe l)
    (s : State) :
    labelSpell l ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  cases l with
  | north n =>
    cases n <;> first
      | exact safe_lo_spelling_ne _ _ _ h s he
      | (have hc := congrArg (fun a : String => a.toList[27]?) he
         dsimp only [labelSpell, northPortSpell, northBase] at hc ⊢
         simpa [String.toList_append] using hc)
  | guide p next port =>
    cases port <;>
      (have hc := congrArg (fun a : String => a.toList[7]?) he
       dsimp only [labelSpell, northPortSpell, northBase, guidePortSpell] at hc ⊢
       simpa [String.toList_append] using hc)
  | _ =>
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [labelSpell, northPortSpell, northBase, guidePortSpell] at hc
    simp [String.toList_append] at hc

theorem station_lo3_spelling_reader (s s' : State) (b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ stationPiece true s' b')
    (hf : physicalSpell t zm =
      some (labelSpell (.north (.lo true s 3)))) :
    ∃ r : Role, (readerPos b' r, readerTile true s' b' r) = (q,t) := by
  rcases station_reader_or_noLo3Zm s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    exact ⟨r,he⟩
  · unfold NoLo3Zm at hn
    cases he : t zm with
    | none => simp [physicalSpell, he] at hf
    | some l =>
      simp only [physicalSpell, he, Option.map_some,
        Option.some.injEq] at hf
      exact False.elim (noLo3_spelling_ne l (hn l he) s hf)

theorem reader_nonlu_noLo3Zm (s : State) (b : Bool) (r : Role)
    (hr : r ≠ .lu) : NoLo3Zm (readerTile true s b r) := by
  cases r <;> cases ht : hasTail s <;> cases b <;>
    simp_all [NoLo3Zm, Lo3Safe, readerTile, rawTile, zm, xm, xp, ym, yp, zp]

theorem reader_lo3_role (s s' : State) (b' : Bool) (r : Role)
    (hf : physicalSpell (readerTile true s' b' r) zm =
      some (labelSpell (.north (.lo true s 3)))) : r = .lu := by
  by_contra hr
  have hn := reader_nonlu_noLo3Zm s' b' r hr
  cases he : readerTile true s' b' r zm with
  | none => simp [physicalSpell, he] at hf
  | some l =>
    simp only [physicalSpell, he, Option.map_some, Option.some.injEq] at hf
    exact noLo3_spelling_ne l (hn l he) s hf

theorem bitsCode_startsWith_000 (w : List Bool) :
    (bitsCode w).startsWith "000" = true ↔
      [false, false, false] <+: w := by
  cases w with
  | nil => simp [bitsCode, String.startsWith_string_iff]
  | cons a w =>
    cases a <;> cases w with
    | nil => simp [bitsCode, String.startsWith_string_iff]
    | cons b w =>
      cases b <;> cases w with
      | nil => simp [bitsCode, String.startsWith_string_iff]
      | cons c w =>
        cases c <;>
          simp [bitsCode, String.startsWith_string_iff,
            String.toList_append]

theorem tailNameClass_sourceName (s : State) :
    tailNameClass (sourceName s) = hasTail s := by
  cases s with
  | body p =>
    change tailNameClass ("Q6SER.BODY.15.0.p" ++ bitsCode p.1) =
      decide ([false, false, false] <+: p.1)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simpa [tailNameClass, sourceName, String.startsWith_string_iff,
      String.toList_append] using bitsCode_startsWith_000 p.1
  | _ =>
    simp [tailNameClass, sourceName, hasTail,
      String.startsWith_string_iff, String.toList_append]

theorem hasTail_eq_of_sourceName_eq (s s' : State)
    (h : sourceName s = sourceName s') : hasTail s = hasTail s' := by
  rw [← tailNameClass_sourceName s, ← tailNameClass_sourceName s', h]

theorem lu_physical_of_input (s s' : State) (b b' : Bool)
    (hf : physicalSpell (readerTile true s' b' .lu) zm =
      some (labelSpell (.north (.lo true s 3)))) :
    physicalSpell (readerTile true s' b' .lu) =
      physicalSpell (readerTile true s b .lu) := by
  have hinput : physicalSpell (readerTile true s' b' .lu) zm =
      some (labelSpell (.north (.lo true s' 3))) := by
    simp [physicalSpell, readerTile, rawTile, zm]
  rw [hinput] at hf
  have hspell : labelSpell (.north (.lo true s' 3)) =
      labelSpell (.north (.lo true s 3)) := Option.some.inj hf
  have hs : sourceName s' = sourceName s := by
    dsimp only [labelSpell, northPortSpell, northBase, stateSpell] at hspell ⊢
    simpa only [String.append_left_inj, String.append_right_inj] using hspell
  have ht : hasTail s' = hasTail s := hasTail_eq_of_sourceName_eq s' s hs
  have hln : labelSpell (.north (.ln true s' 0)) =
      labelSpell (.north (.ln true s 0)) := by
    dsimp only [labelSpell, northPortSpell, northBase, stateSpell] at hs ⊢
    simpa only [String.append_left_inj, String.append_right_inj] using hs
  have hlnDown : labelSpell (.downDown (.north (.ln true s' 0))) =
      labelSpell (.downDown (.north (.ln true s 0))) := by
    dsimp only [labelSpell] at hln ⊢
    simpa only [String.append_left_inj, String.append_right_inj] using hln
  funext e
  cases htail : hasTail s <;>
  rcases e with ⟨axis, sign⟩ <;>
  fin_cases axis <;> cases sign <;>
    simp [physicalSpell, readerTile, rawTile, ht, htail, hln, hlnDown,
      hspell, xm, xp, zm]

/-- Exact next-LU receiver inside the full semantic odd station image. -/
theorem string_lo3_fibre_proof (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stringFamily.fibre zm
      (some (labelSpell (.north (.lo true s 3)))) =
      {physicalSpell (readerTile true s b .lu)} := by
  apply Finset.ext
  intro t
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨s',b',q,a,hm,he⟩ :=
      (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff t).mp ht
    subst t
    obtain ⟨r,hr⟩ := station_lo3_spelling_reader s s' b' q a hm hf
    cases hr
    have hrole := reader_lo3_role s s' b' r hf
    subst r
    exact lu_physical_of_input s s' b b' hf
  · rintro rfl
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff _).mpr
      refine ⟨s,b,readerPos b .lu,readerTile true s b .lu,?_,rfl⟩
      simp [stationPiece, nativePiece, readerPiece]
    · simp [physicalSpell, readerTile, rawTile, zm, xp]

end Tile.Construction.Prefix.StringLo3



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.StringLo3 in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.Tail in
open Tile.Construction.Prefix.Guide in
open Tile.Construction.Prefix.Spelling in
theorem solution :
    ∀ (s : State) (b : Bool),
    Tile.Construction.Prefix.OddFamily.stringFamily.fibre zm
      (some (labelSpell (.north (.lo true s 3)))) =
      {physicalSpell (readerTile true s b .lu)} :=
  @Tile.Construction.Prefix.StringLo3.string_lo3_fibre_proof
end
