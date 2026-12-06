-- Prove2me | solution 1 for Tile.Construction.Tower.LineageTransport.source_comp
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:11:15.236064+00:00
-- url     : https://prove2.me/submissions/50535b32-0de4-40ec-af0a-5e9913eec7fe

import Definitions.hex_14.hex_e4.Def_Tile_Construction_Tower_LineageTransportEarly

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem WordVersion.reindex_comp (f g : Nat → Nat) (word : WordVersion) :
    word.reindex (g ∘ f) = (word.reindex f).reindex g := by
  cases word with
  | mk sender anchor job version bits => cases anchor <;> rfl

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Tower.LineageTransport
section

set_option autoImplicit false

namespace Tile.Construction.Tower.LineageTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem receiverContext_comp (f g : Nat → Nat) (context : ReceiverContext code) :
    SourceTransport.receiverContext (g ∘ f) context =
      SourceTransport.receiverContext g (SourceTransport.receiverContext f context) := by
  cases context
  simp only [SourceTransport.receiverContext,WordVersion.reindex_comp,EntryRef.reindex_comp]

theorem selecting_comp (f g : Nat → Nat) (first middle last : SelectStationRole)
    (firstChoice middleChoice lastChoice : Option EntryRef)
    (leading : SourceTransport.Selecting f first middle firstChoice middleChoice)
    (trailing : SourceTransport.Selecting g middle last middleChoice lastChoice) :
    SourceTransport.Selecting (g ∘ f) first last firstChoice lastChoice := by
  obtain ⟨wordA,sideA,oddA,frameA,columnA,slotA,stateA,prefixA,choiceA⟩ := leading
  obtain ⟨wordB,sideB,oddB,frameB,columnB,slotB,stateB,prefixB,choiceB⟩ := trailing
  refine ⟨?_,sideB.trans sideA,oddB.trans oddA,frameB.trans frameA,
    columnB.trans columnA,slotB.trans slotA,stateB.trans stateA,prefixB.trans prefixA,?_⟩
  · calc
      last.word = middle.word.reindex g := wordB
      _ = (first.word.reindex f).reindex g := congrArg (WordVersion.reindex g) wordA
      _ = first.word.reindex (g ∘ f) := (WordVersion.reindex_comp f g first.word).symm
  · cases firstChoice with
    | none =>
        obtain ⟨middleNone,seenA⟩ := choiceA
        rw [middleNone] at choiceB
        exact ⟨choiceB.1,seenA.trans choiceB.2⟩
    | some ref =>
        obtain ⟨middleSome,rowA⟩ := choiceA
        rw [middleSome] at choiceB
        refine ⟨?_,choiceB.2.trans rowA⟩
        exact choiceB.1.trans (congrArg some (EntryRef.reindex_comp f g ref).symm)

theorem returning_comp (f g : Nat → Nat) (first middle last : SelectReturnRole)
    (leading : SourceTransport.Returning f first middle)
    (trailing : SourceTransport.Returning g middle last) :
    SourceTransport.Returning (g ∘ f) first last := by
  obtain ⟨wordA,sideA,oddA,frameA,extraA,indexA,columnA,keyA,stateA,prefixA,rowA⟩ := leading
  obtain ⟨wordB,sideB,oddB,frameB,extraB,indexB,columnB,keyB,stateB,prefixB,rowB⟩ := trailing
  refine ⟨?_,sideB.trans sideA,oddB.trans oddA,frameB.trans frameA,
    extraB.trans extraA,indexB.trans indexA,columnB.trans columnA,keyB.trans keyA,
    stateB.trans stateA,prefixB.trans prefixA,rowB.trans rowA⟩
  calc
    last.word = middle.word.reindex g := wordB
    _ = (first.word.reindex f).reindex g := congrArg (WordVersion.reindex g) wordA
    _ = first.word.reindex (g ∘ f) := (WordVersion.reindex_comp f g first.word).symm

open Tile.Construction.Prefix.Source.SourceTransport

/-- Reindexing only changes the two rooted references, not native moves. -/
theorem dispatchRoot_comp (f g : Nat → Nat) (root : Dispatch.Root) :
    dispatchRoot (g ∘ f) root = dispatchRoot g (dispatchRoot f root) := by
  cases root <;> cases_type* WordVersion <;> cases_type* EntryRef <;> rfl

theorem outgoingPiece_comp (f g : Nat → Nat) (piece :
    Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) :
    outgoingPiece (g ∘ f) piece = outgoingPiece g (outgoingPiece f piece) := by
  cases piece <;> (try cases_type* DelayRun) <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem dispatchPiece_comp (f g : Nat → Nat) (piece : Dispatch.SourcePiece) :
    dispatchPiece (g ∘ f) piece = dispatchPiece g (dispatchPiece f piece) := by
  cases piece <;> cases_type* Dispatch.Root <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem pendingOut_iff (f : Nat → Nat)
    (a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) :
    PendingOutgoing f a b ↔
      (∃ v : OutView,
        outView a.source = some v ∧
        outView b.source = some (outViewReindex f v)) ∧
      a.choice = none ∧ b.choice = none ∧
      (a.source.moves a.frame.turn).take (a.index.val + 1) =
        (b.source.moves b.frame.turn).take (b.index.val + 1) := by
  rcases a with ⟨ar, ap, sa, fa, fca, nwa, ia, cha, cea⟩
  rcases b with ⟨br, bp, sb, fb, fcb, nwb, ib, chb, ceb⟩
  -- Eliminate non-station sources before splitting the other source.
  -- Only the station/station leaf needs tuple injectivity.
  cases sa <;> try (solve | simp only [PendingOutgoing,outView,reduceCtorEq,
    false_and,and_false,exists_false])
  all_goals cases sb <;>
    simp [PendingOutgoing, outView, outViewReindex,
      Prod.mk.injEq, eq_comm, and_assoc, and_left_comm, and_comm]

theorem pendingDisp_iff (f : Nat → Nat)
    (a b : Dispatch.Occurrence) :
    PendingDispatch f a b ↔
      (∃ v : DispView,
        dispView a.source = some v ∧
        dispView b.source = some (dispViewReindex f v)) ∧
      a.choice = none ∧ b.choice = none ∧
      a.source.moves.take (a.index.val + 1) =
        b.source.moves.take (b.index.val + 1) := by
  rcases a with ⟨ar, ap, sa, ia, cha, cea⟩
  rcases b with ⟨br, bp, sb, ib, chb, ceb⟩
  cases sa <;> cases sb <;>
    simp [PendingDispatch, dispView, dispViewReindex,
      Prod.mk.injEq, eq_comm, and_assoc, and_left_comm, and_comm]

theorem outView_piece (f : Nat → Nat)
    (p : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) :
    outView (outgoingPiece f p) =
      (outView p).map (outViewReindex f) := by
  cases p <;> rfl

theorem dispView_piece (f : Nat → Nat) (p : Dispatch.SourcePiece) :
    dispView (dispatchPiece f p) =
      (dispView p).map (dispViewReindex f) := by
  cases p <;> rfl

theorem outViewReindex_comp (f g : Nat → Nat) (v : OutView) :
    outViewReindex (g ∘ f) v = outViewReindex g (outViewReindex f v) := by
  rcases v with ⟨word,rest⟩
  simp only [outViewReindex, WordVersion.reindex_comp]

theorem dispViewReindex_comp (f g : Nat → Nat) (v : DispView) :
    dispViewReindex (g ∘ f) v = dispViewReindex g (dispViewReindex f v) := by
  rcases v with ⟨root,rest⟩
  simp only [dispViewReindex, dispatchRoot_comp]

theorem outView_option_comp (f g : Nat → Nat) (o : Option OutView) :
    (o.map (outViewReindex f)).map (outViewReindex g) =
      o.map (outViewReindex (g ∘ f)) := by
  cases o with
  | none => rfl
  | some v => simp [outViewReindex_comp]

theorem dispView_option_comp (f g : Nat → Nat) (o : Option DispView) :
    (o.map (dispViewReindex f)).map (dispViewReindex g) =
      o.map (dispViewReindex (g ∘ f)) := by
  cases o with
  | none => rfl
  | some v => simp [dispViewReindex_comp]

theorem ref_option_comp (f g : Nat → Nat) (o : Option EntryRef) :
    (o.map (EntryRef.reindex f)).map (EntryRef.reindex g) =
      o.map (EntryRef.reindex (g ∘ f)) := by
  cases o with
  | none => rfl
  | some r => simp [EntryRef.reindex_comp]

theorem ref_option_map_none (f : Nat → Nat) (o : Option EntryRef) :
    o.map (EntryRef.reindex f) = none ↔ o = none := by
  cases o <;> simp

theorem out_step_view (f : Nat → Nat) {a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Outgoing f a b) :
    outView b.source = (outView a.source).map (outViewReindex f) := by
  rcases h with ⟨_, _, _, _, hs | hp⟩
  · exact (by simpa [hs.1] using outView_piece f a.source)
  · rcases (pendingOut_iff f a b).mp hp with
      ⟨⟨v, ha, hb⟩, _, _, _⟩
    simp [ha, hb]

theorem out_step_choice (f : Nat → Nat)
    {a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Outgoing f a b) :
    b.choice = a.choice.map (EntryRef.reindex f) := by
  rcases h with ⟨_, _, _, _, hs | hp⟩
  · exact hs.2
  · rcases (pendingOut_iff f a b).mp hp with
      ⟨_, ha, hb, _⟩
    simp [ha, hb]

theorem out_step_seen (f : Nat → Nat) {a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Outgoing f a b) :
    (a.source.moves a.frame.turn).take (a.index.val+1) =
      (b.source.moves b.frame.turn).take (b.index.val+1) := by
  rcases h with ⟨_, _, hframe, hidx, hs | hp⟩
  · calc
      (a.source.moves a.frame.turn).take (a.index.val+1) =
          ((outgoingPiece f a.source).moves a.frame.turn).take
            (a.index.val+1) := by rw [outgoing_moves_reindex]
      _ = (b.source.moves b.frame.turn).take (b.index.val+1) := by
          simp [hs.1, hframe, hidx]
  · exact ((pendingOut_iff f a b).mp hp).2.2.2

theorem disp_step_view (f : Nat → Nat)
    {a b : Dispatch.Occurrence} (h : Dispatching f a b) :
    dispView b.source = (dispView a.source).map (dispViewReindex f) := by
  rcases h with ⟨_, _, _, hs | hp⟩
  · simpa [hs.1] using dispView_piece f a.source
  · rcases (pendingDisp_iff f a b).mp hp with
      ⟨⟨v, ha, hb⟩, _, _, _⟩
    simp [ha, hb]

theorem disp_step_choice (f : Nat → Nat)
    {a b : Dispatch.Occurrence} (h : Dispatching f a b) :
    b.choice = a.choice.map (EntryRef.reindex f) := by
  rcases h with ⟨_, _, _, hs | hp⟩
  · exact hs.2
  · rcases (pendingDisp_iff f a b).mp hp with ⟨_, ha, hb, _⟩
    simp [ha, hb]

theorem disp_step_seen (f : Nat → Nat)
    {a b : Dispatch.Occurrence} (h : Dispatching f a b) :
    a.source.moves.take (a.index.val+1) =
      b.source.moves.take (b.index.val+1) := by
  rcases h with ⟨_, _, hidx, hs | hp⟩
  · calc
      a.source.moves.take (a.index.val+1) =
          (dispatchPiece f a.source).moves.take (a.index.val+1) := by
            rw [dispatch_moves_reindex]
      _ = b.source.moves.take (b.index.val+1) := by
            simp [hs.1, hidx]
  · exact ((pendingDisp_iff f a b).mp hp).2.2.2

theorem out_pending_close (f g : Nat → Nat)
    (a b c : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hvAB : outView b.source =
      (outView a.source).map (outViewReindex f))
    (hvAC : outView c.source =
      (outView a.source).map (outViewReindex (g ∘ f)))
    (hcAC : c.choice =
      a.choice.map (EntryRef.reindex (g ∘ f)))
    (hseenAC :
      (a.source.moves a.frame.turn).take (a.index.val+1) =
        (c.source.moves c.frame.turn).take (c.index.val+1))
    (hbSome : (outView b.source).isSome = true)
    (hcNone : c.choice = none) :
    PendingOutgoing (g ∘ f) a c := by
  cases ha : outView a.source with
  | none =>
      have hbNone : outView b.source = none := by
        simpa [ha] using hvAB
      have bad : False := by simpa [hbNone] using hbSome
      exact False.elim bad
  | some v =>
      have hcView :
          outView c.source = some (outViewReindex (g ∘ f) v) := by
        simpa [ha] using hvAC
      have haNone : a.choice = none :=
        (ref_option_map_none (g ∘ f) a.choice).mp
          (hcAC.symm.trans hcNone)
      exact (pendingOut_iff (g ∘ f) a c).2
        ⟨⟨v, ha, hcView⟩, haNone, hcNone, hseenAC⟩

theorem disp_pending_close (f g : Nat → Nat)
    (a b c : Dispatch.Occurrence)
    (hvAB : dispView b.source =
      (dispView a.source).map (dispViewReindex f))
    (hvAC : dispView c.source =
      (dispView a.source).map (dispViewReindex (g ∘ f)))
    (hcAC : c.choice =
      a.choice.map (EntryRef.reindex (g ∘ f)))
    (hseenAC :
      a.source.moves.take (a.index.val+1) =
        c.source.moves.take (c.index.val+1))
    (hbSome : (dispView b.source).isSome = true)
    (hcNone : c.choice = none) :
    PendingDispatch (g ∘ f) a c := by
  cases ha : dispView a.source with
  | none =>
      have hbNone : dispView b.source = none := by
        simpa [ha] using hvAB
      have bad : False := by simpa [hbNone] using hbSome
      exact False.elim bad
  | some v =>
      have hcView :
          dispView c.source = some (dispViewReindex (g ∘ f) v) := by
        simpa [ha] using hvAC
      have haNone : a.choice = none :=
        (ref_option_map_none (g ∘ f) a.choice).mp
          (hcAC.symm.trans hcNone)
      exact (pendingDisp_iff (g ∘ f) a c).2
        ⟨⟨v, ha, hcView⟩, haNone, hcNone, hseenAC⟩

theorem outgoing_comp (f g : Nat → Nat)
    (a b c : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hab : Outgoing f a b) (hbc : Outgoing g b c) :
    Outgoing (g ∘ f) a c := by
  have hvAB := out_step_view f hab
  have hvBC := out_step_view g hbc
  have hchAB := out_step_choice f hab
  have hchBC := out_step_choice g hbc
  have hseenAC := (out_step_seen f hab).trans (out_step_seen g hbc)
  have hvAC :
      outView c.source =
        (outView a.source).map (outViewReindex (g ∘ f)) := by
    calc
      outView c.source =
          (outView b.source).map (outViewReindex g) := hvBC
      _ = ((outView a.source).map (outViewReindex f)).map
            (outViewReindex g) := by rw [hvAB]
      _ = (outView a.source).map (outViewReindex (g ∘ f)) :=
            outView_option_comp f g (outView a.source)
  have hchAC :
      c.choice = a.choice.map (EntryRef.reindex (g ∘ f)) := by
    calc
      c.choice = b.choice.map (EntryRef.reindex g) := hchBC
      _ = (a.choice.map (EntryRef.reindex f)).map
            (EntryRef.reindex g) := by rw [hchAB]
      _ = a.choice.map (EntryRef.reindex (g ∘ f)) :=
            ref_option_comp f g a.choice
  rcases hab with ⟨habR, habP, habF, habI, ab⟩
  rcases hbc with ⟨hbcR, hbcP, hbcF, hbcI, bc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      c.ref = b.ref.reindex g := hbcR
      _ = (a.ref.reindex f).reindex g := by rw [habR]
      _ = a.ref.reindex (g ∘ f) :=
          (EntryRef.reindex_comp f g a.ref).symm
  · calc
      c.parent = b.parent.reindex g := hbcP
      _ = (a.parent.reindex f).reindex g := by rw [habP]
      _ = a.parent.reindex (g ∘ f) :=
          (EntryRef.reindex_comp f g a.parent).symm
  · exact hbcF.trans habF
  · exact hbcI.trans habI
  · rcases ab with ⟨hsAB, _⟩ | hpAB
    · rcases bc with ⟨hsBC, _⟩ | hpBC
      · left
        constructor
        · calc
            c.source = outgoingPiece g b.source := hsBC
            _ = outgoingPiece g (outgoingPiece f a.source) := by rw [hsAB]
            _ = outgoingPiece (g ∘ f) a.source :=
                (outgoingPiece_comp f g a.source).symm
        · exact hchAC
      · right
        rcases (pendingOut_iff g b c).mp hpBC with
          ⟨⟨v, hbV, hcV⟩, hbNone, hcNone, hseenBC⟩
        have hbSome : (outView b.source).isSome = true := by
          simp [hbV]
        exact out_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone
    · rcases bc with ⟨hsBC, _⟩ | hpBC
      · right
        rcases (pendingOut_iff f a b).mp hpAB with
          ⟨⟨v, haV, hbV⟩, haNone, hbNone, hseenAB⟩
        have hbSome : (outView b.source).isSome = true := by
          simp [hbV]
        have hcNone : c.choice = none := by
          simpa [hbNone] using hchBC
        exact out_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone
      · right
        rcases (pendingOut_iff f a b).mp hpAB with
          ⟨⟨v, haV, hbV⟩, haNone, hbNone, hseenAB⟩
        rcases (pendingOut_iff g b c).mp hpBC with
          ⟨⟨v', hbV', hcV⟩, hbNone', hcNone, hseenBC⟩
        have hbSome : (outView b.source).isSome = true := by
          simp [hbV]
        exact out_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone

theorem dispatching_comp (f g : Nat → Nat)
    (a b c : Dispatch.Occurrence)
    (hab : Dispatching f a b) (hbc : Dispatching g b c) :
    Dispatching (g ∘ f) a c := by
  have hvAB := disp_step_view f hab
  have hvBC := disp_step_view g hbc
  have hchAB := disp_step_choice f hab
  have hchBC := disp_step_choice g hbc
  have hseenAC := (disp_step_seen f hab).trans (disp_step_seen g hbc)
  have hvAC :
      dispView c.source =
        (dispView a.source).map (dispViewReindex (g ∘ f)) := by
    calc
      dispView c.source =
          (dispView b.source).map (dispViewReindex g) := hvBC
      _ = ((dispView a.source).map (dispViewReindex f)).map
            (dispViewReindex g) := by rw [hvAB]
      _ = (dispView a.source).map (dispViewReindex (g ∘ f)) :=
            dispView_option_comp f g (dispView a.source)
  have hchAC :
      c.choice = a.choice.map (EntryRef.reindex (g ∘ f)) := by
    calc
      c.choice = b.choice.map (EntryRef.reindex g) := hchBC
      _ = (a.choice.map (EntryRef.reindex f)).map
            (EntryRef.reindex g) := by rw [hchAB]
      _ = a.choice.map (EntryRef.reindex (g ∘ f)) :=
            ref_option_comp f g a.choice
  rcases hab with ⟨habR, habP, habI, ab⟩
  rcases hbc with ⟨hbcR, hbcP, hbcI, bc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      c.ref = b.ref.reindex g := hbcR
      _ = (a.ref.reindex f).reindex g := by rw [habR]
      _ = a.ref.reindex (g ∘ f) :=
          (EntryRef.reindex_comp f g a.ref).symm
  · calc
      c.parent = b.parent.reindex g := hbcP
      _ = (a.parent.reindex f).reindex g := by rw [habP]
      _ = a.parent.reindex (g ∘ f) :=
          (EntryRef.reindex_comp f g a.parent).symm
  · exact hbcI.trans habI
  · rcases ab with ⟨hsAB, _⟩ | hpAB
    · rcases bc with ⟨hsBC, _⟩ | hpBC
      · left
        constructor
        · calc
            c.source = dispatchPiece g b.source := hsBC
            _ = dispatchPiece g (dispatchPiece f a.source) := by rw [hsAB]
            _ = dispatchPiece (g ∘ f) a.source :=
                (dispatchPiece_comp f g a.source).symm
        · exact hchAC
      · right
        rcases (pendingDisp_iff g b c).mp hpBC with
          ⟨⟨v, hbV, hcV⟩, hbNone, hcNone, hseenBC⟩
        have hbSome : (dispView b.source).isSome = true := by
          simp [hbV]
        exact disp_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone
    · rcases bc with ⟨hsBC, _⟩ | hpBC
      · right
        rcases (pendingDisp_iff f a b).mp hpAB with
          ⟨⟨v, haV, hbV⟩, haNone, hbNone, hseenAB⟩
        have hbSome : (dispView b.source).isSome = true := by
          simp [hbV]
        have hcNone : c.choice = none := by
          simpa [hbNone] using hchBC
        exact disp_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone
      · right
        rcases (pendingDisp_iff f a b).mp hpAB with
          ⟨⟨v, haV, hbV⟩, haNone, hbNone, hseenAB⟩
        rcases (pendingDisp_iff g b c).mp hpBC with
          ⟨⟨v', hbV', hcV⟩, hbNone', hcNone, hseenBC⟩
        have hbSome : (dispView b.source).isSome = true := by
          simp [hbV]
        exact disp_pending_close f g a b c hvAB hvAC hchAC
          hseenAC hbSome hcNone

/-- Composition for the fixed authenticated sum uses its actual five
constructors; the native source branches retain their pending refinements. -/
theorem source_comp_proof (f g : Nat → Nat) (first middle last : AuthSource code hcode hseed)
    (leading : SourceTransport.Source f first middle)
    (trailing : SourceTransport.Source g middle last) :
    SourceTransport.Source (g ∘ f) first last := by
  cases first <;> cases middle
  all_goals simp only [SourceTransport.Source] at leading
  all_goals try contradiction
  all_goals cases last
  all_goals simp only [SourceTransport.Source] at trailing ⊢
  all_goals try contradiction
  case receiver.receiver.receiver contextA roleA contextB roleB contextC roleC =>
    refine ⟨?_,trailing.2.trans leading.2⟩
    calc
      contextC = SourceTransport.receiverContext g contextB := trailing.1
      _ = SourceTransport.receiverContext g (SourceTransport.receiverContext f contextA) :=
        congrArg (SourceTransport.receiverContext g) leading.1
      _ = SourceTransport.receiverContext (g ∘ f) contextA :=
        (receiverContext_comp f g contextA).symm
  case selectStation.selectStation.selectStation roleA choiceA roleB choiceB roleC choiceC =>
    exact selecting_comp f g roleA roleB roleC choiceA choiceB choiceC leading trailing
  case selectReturn.selectReturn.selectReturn roleA choiceA roleB choiceB roleC choiceC =>
    refine ⟨returning_comp f g roleA roleB roleC leading.1 trailing.1,?_⟩
    calc
      choiceC = choiceB.reindex g := trailing.2
      _ = (choiceA.reindex f).reindex g := congrArg (EntryRef.reindex g) leading.2
      _ = choiceA.reindex (g ∘ f) := (EntryRef.reindex_comp f g choiceA).symm
  case dispatch.dispatch.dispatch occurrenceA occurrenceB occurrenceC =>
    exact dispatching_comp f g occurrenceA occurrenceB occurrenceC leading trailing
  case outgoing.outgoing.outgoing occurrenceA occurrenceB occurrenceC =>
    exact outgoing_comp f g occurrenceA occurrenceB occurrenceC leading trailing

section RecordTransport

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancestryA : AuthenticatedAncestry rawA} {ancestryB : AuthenticatedAncestry rawB}
  {ancestryC : AuthenticatedAncestry rawC}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence} {ownerA ownerB ownerC : Position 2}

end RecordTransport

end

end Tile.Construction.Tower.LineageTransport



end

section
universe u
open Tile in
open Tile.Construction in
open Tile.Construction.Tower in
open Tile.Construction.Tower.LineageTransport in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Prefix.DecoderWitness in
open Tile.Construction.Prefix.Source.SourceTransport in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (f g : Nat → Nat) (first middle last : AuthSource code hcode hseed)
    (leading : SourceTransport.Source f first middle)
    (trailing : SourceTransport.Source g middle last),
    SourceTransport.Source (g ∘ f) first last :=
  @Tile.Construction.Tower.LineageTransport.source_comp_proof
end
