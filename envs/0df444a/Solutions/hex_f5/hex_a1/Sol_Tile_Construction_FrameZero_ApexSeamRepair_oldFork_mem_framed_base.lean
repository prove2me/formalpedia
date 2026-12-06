-- Prove2me | solution 1 for Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:15:52.271873+00:00
-- url     : https://prove2.me/submissions/752f97e2-83c5-4a36-a6d8-9117e4b72f47

import Definitions.hex_a5.hex_28.Def_Tile_Construction_FrameZero_Base_grp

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

-- source: Tile.Construction.Prefix.ProbeStation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStore

open Tile.Construction.Prefix.ProbeNativeReturn

open Tile.Construction.Prefix.ProbeGuide

open Tile.Construction.Prefix.ProbeStationShift

theorem fork_guide_bond (p : Parity) (s : State) (b : Bool) :
    forkTile p s b xm = some (.guide p (step s b).2 .fork) := by
  simp [forkTile, xm, zp, yp]

end Tile.Construction.Prefix.ProbeStation



end

-- source: Tile.Construction.FrameZero.ProbeSemantics
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeSemantics

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

open Tile.Construction.FrameZero.Probe

@[simp] theorem stationTile_finalFork (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Prefix.ProbeFamily.stationTile ⟨(p, s, b), finalForkIndex p s b⟩ =
      forkTile p s b := by
  simp [Tile.Construction.Prefix.ProbeFamily.stationTile, finalForkIndex, stationPiece,
    stationPrefix, List.getElem_append_right]

/-- The source reset key records terminal completion exactly. -/
@[simp] theorem resetKey_eq_terminalKey_iff (s : State) :
    resetKey s = .terminalKey ↔ s = .done true := by
  cases s <;> simp [resetKey]
  case done b => cases b <;> simp [resetKey]

/-- The final decision fork's race-facing port carries the source reset key. -/
theorem fork_reset_port (p : Parity) (s : State) (b : Bool) :
    forkTile p s b yp = some (.resetStart p (resetKey (step s b).2)) := by
  simp [forkTile, xm, zp, yp]

/-- Reading a literal prefix never evaluates the symbolic suffix. -/
theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

/-- A fixed character mismatch refutes `startsWith` without reducing either
suffix. -/
theorem startsWith_false_of_char_mismatch
    (text pat : String) (k : Nat) (a b : Char)
    (hpat : pat.toList[k]? = some a)
    (htext : text.toList[k]? = some b)
    (hne : a ≠ b) :
    text.startsWith pat = false := by
  cases h : text.startsWith pat with
  | false => rfl
  | true =>
      have hp : pat.toList <+: text.toList :=
        String.startsWith_string_iff.mp h
      obtain ⟨tail, htail⟩ := hp
      have hk : k < pat.toList.length :=
        (List.getElem?_eq_some_iff.mp hpat).1
      have hget : text.toList[k]? = pat.toList[k]? := by
        rw [← htail, List.getElem?_append_left hk]
      have hab : some b = some a :=
        htext.symm.trans (hget.trans hpat)
      exact (hne (Option.some.inj hab).symm).elim

/-- A literal head is a prefix of itself followed by an opaque suffix. -/
theorem startsWith_append_self (pre tail : String) :
    (pre ++ tail).startsWith pre = true := by
  apply String.startsWith_string_iff.mpr
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem northBase_char7 (raw : String) :
    (northBase raw).toList[7]? = some 'n' := by
  change
    (("c43-r1-north[north17[base," ++ raw) ++ "]]").toList[7]? =
      some 'n'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-north[north17[base," _ (by decide)]
  decide

theorem northBridge_char7
    (tr : Tile.Construction.Prefix.ProbeReader.Transition)
    (number : Fin 2) (outgoing : Bool) :
    (northPortSpell (.bridge tr number outgoing)).toList[7]? = some 'n' := by
  change
    ("c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
      toString number.val ++ "," ++ (if outgoing then "out" else "in") ++
      "]]").toList[7]? = some 'n'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-north[north17[bridge," _ (by decide)]
  decide

theorem northPortSpell_char7 :
    ∀ n : NorthPort, (northPortSpell n).toList[7]? = some 'n'
  | .lo p s level => northBase_char7 _
  | .ln p s edge => northBase_char7 _
  | .bi p s => northBase_char7 _
  | .cp p s => northBase_char7 _
  | .branch p s b => northBase_char7 _
  | .q p s b => northBase_char7 _
  | .d p s b => northBase_char7 _
  | .sa p s b => northBase_char7 _
  | .store tr edge => northBase_char7 _
  | .northPath tr edge => northBase_char7 _
  | .evenJog tr edge => northBase_char7 _
  | .evenDrop tr edge => northBase_char7 _
  | .oddRepair tr edge => northBase_char7 _
  | .returnPath tr edge => northBase_char7 _
  | .bridge tr number outgoing => northBridge_char7 tr number outgoing

theorem guideEntrance_char13 (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).toList[13]? = some 'i' := by
  change
    ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[13]? = some 'i'
  simp only [String.append_assoc]
  rw [prefix_char 13 "c43-r1-guide-in[" _ (by decide)]
  decide

theorem guideEntrance_char7 (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).toList[7]? = some 'g' := by
  change
    ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[7]? = some 'g'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-guide-in[" _ (by decide)]
  decide

theorem guideEdge_char7
    (p : Parity) (s : State) (i : Fin 62) :
    (guidePortSpell p s (.edge i)).toList[7]? = some 'e' := by
  change
    ("c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
      toString i.val ++ "]").toList[7]? = some 'e'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-edge[guide," _ (by decide)]
  decide

theorem guideFork_char7 (p : Parity) (s : State) :
    (guidePortSpell p s .fork).toList[7]? = some 'g' := by
  change
    ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[7]? = some 'g'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-guide-fork[" _ (by decide)]
  decide

theorem northPortSpell_not_fork (n : NorthPort) :
    (northPortSpell n).startsWith "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (northPortSpell n) "c43-r1-guide-fork[" 7 'g' 'n'
    (by decide) (northPortSpell_char7 n) (by decide)

theorem northPortSpell_not_reset (n : NorthPort) :
    (northPortSpell n).startsWith "c43-r1-reset-start[" = false :=
  startsWith_false_of_char_mismatch
    (northPortSpell n) "c43-r1-reset-start[" 7 'r' 'n'
    (by decide) (northPortSpell_char7 n) (by decide)

theorem guideEntrance_not_fork (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).startsWith
      "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (guidePortSpell p s .entrance) "c43-r1-guide-fork[" 13 'f' 'i'
    (by decide) (guideEntrance_char13 p s) (by decide)

theorem guideEdge_not_fork
    (p : Parity) (s : State) (i : Fin 62) :
    (guidePortSpell p s (.edge i)).startsWith
      "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (guidePortSpell p s (.edge i)) "c43-r1-guide-fork[" 7 'g' 'e'
    (by decide) (guideEdge_char7 p s i) (by decide)

theorem guideFork_startsWith (p : Parity) (s : State) :
    (guidePortSpell p s .fork).startsWith
      "c43-r1-guide-fork[" = true := by
  change
    ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").startsWith
        "c43-r1-guide-fork[" = true
  simp only [String.append_assoc]
  exact startsWith_append_self _ _

theorem guidePortSpell_not_reset
    (p : Parity) (s : State) (g : GuidePort) :
    (guidePortSpell p s g).startsWith "c43-r1-reset-start[" = false := by
  cases g with
  | entrance =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s .entrance) "c43-r1-reset-start[" 7 'r' 'g'
        (by decide) (guideEntrance_char7 p s) (by decide)
  | edge i =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s (.edge i)) "c43-r1-reset-start[" 7 'r' 'e'
        (by decide) (guideEdge_char7 p s i) (by decide)
  | fork =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s .fork) "c43-r1-reset-start[" 7 'r' 'g'
        (by decide) (guideFork_char7 p s) (by decide)

theorem resetStart_char7 (p : Parity) (k : ResetKey) :
    (labelSpell (.resetStart p k)).toList[7]? = some 'r' := by
  change
    ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell k ++ "]").toList[7]? =
      some 'r'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-reset-start[" _ (by decide)]
  decide

theorem resetStart_not_fork (p : Parity) (k : ResetKey) :
    forkPrefix (some (.resetStart p k)) = false := by
  change (labelSpell (.resetStart p k)).startsWith "c43-r1-guide-fork[" = false
  exact startsWith_false_of_char_mismatch
    (labelSpell (.resetStart p k)) "c43-r1-guide-fork[" 7 'g' 'r'
    (by decide) (resetStart_char7 p k) (by decide)

theorem forkPrefix_iff (o : Option Label) :
    forkPrefix o = true ↔ ∃ p s, o = some (.guide p s .fork) := by
  cases o with
  | none => simp [forkPrefix]
  | some l =>
    cases l with
    | north n =>
      have hfalse : forkPrefix (some (.north n)) = false := by
        change
          (northPortSpell n).startsWith "c43-r1-guide-fork[" = false
        exact northPortSpell_not_fork n
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p, s, h⟩
        have h' : (.north n : Label) = .guide p s .fork :=
          Option.some.inj h
        cases h'
    | guide p s g =>
      cases g with
      | entrance =>
          have hfalse :
              forkPrefix (some (.guide p s .entrance)) = false := by
            change
              (guidePortSpell p s .entrance).startsWith
                "c43-r1-guide-fork[" = false
            exact guideEntrance_not_fork p s
          rw [hfalse]
          constructor
          · intro h
            cases h
          · rintro ⟨p', s', h⟩
            have h' : (.guide p s .entrance : Label) =
                .guide p' s' .fork := Option.some.inj h
            injection h' with hp hs hg
            cases hg
      | edge i =>
          have hfalse :
              forkPrefix (some (.guide p s (.edge i))) = false := by
            change
              (guidePortSpell p s (.edge i)).startsWith
                "c43-r1-guide-fork[" = false
            exact guideEdge_not_fork p s i
          rw [hfalse]
          constructor
          · intro h
            cases h
          · rintro ⟨p', s', h⟩
            have h' : (.guide p s (.edge i) : Label) =
                .guide p' s' .fork := Option.some.inj h
            injection h' with hp hs hg
            cases hg
      | fork =>
          constructor
          · intro _
            exact ⟨p, s, rfl⟩
          · intro _
            change
              (guidePortSpell p s .fork).startsWith
                "c43-r1-guide-fork[" = true
            exact guideFork_startsWith p s
    | resetStart p k =>
      rw [resetStart_not_fork p k]
      constructor
      · intro h
        cases h
      · rintro ⟨p', s', h⟩
        have h' : (.resetStart p k : Label) = .guide p' s' .fork :=
          Option.some.inj h
        cases h'

theorem bitsCode_no_l (w : List Bool) :
    'l' ∉ (Tile.Construction.Prefix.State.bitsCode w).toList := by
  induction w with
  | nil => simp [Tile.Construction.Prefix.State.bitsCode]
  | cons b w ih => cases b <;> simp [Tile.Construction.Prefix.State.bitsCode, String.toList_append,
      ih]

theorem sourceName_no_l (s : State) : 'l' ∉ (sourceName s).toList := by
  have append_no_l (a b : String) (ha : 'l' ∉ a.toList) (hb : 'l' ∉ b.toList) :
      'l' ∉ (a ++ b).toList := by
    intro h
    have h' : 'l' ∈ a.toList ++ b.toList := by
      simpa only [String.toList_append] using h
    rcases List.mem_append.mp h' with h' | h'
    · exact ha h'
    · exact hb h'
  cases s with
  | head => decide
  | bad => decide
  | start p =>
      exact append_no_l "PROBE6.S.b1.seen0.p" (Tile.Construction.Prefix.State.bitsCode p.1)
        (by decide) (bitsCode_no_l p.1)
  | digits0 p =>
      exact append_no_l "PROBE6.P.b1.seen0.p" (Tile.Construction.Prefix.State.bitsCode p.1)
        (by decide) (bitsCode_no_l p.1)
  | digits1 borrow p =>
      cases borrow <;>
        exact append_no_l _ (Tile.Construction.Prefix.State.bitsCode p.1)
          (by decide) (bitsCode_no_l p.1)
  | ending borrow p =>
      cases borrow <;>
        exact append_no_l _ (Tile.Construction.Prefix.State.bitsCode p.1)
          (by decide) (bitsCode_no_l p.1)
  | done borrow => cases borrow <;> decide

theorem string_endsWith_iff (s q : String) :
    s.endsWith q = true ↔ q.toList <:+ s.toList := by
  rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
  simp

theorem endsWith_append_self (pre tail : String) :
    (pre ++ tail).endsWith tail = true := by
  apply (string_endsWith_iff _ _).mpr
  rw [String.toList_append]
  exact List.suffix_append _ _

theorem endsWith_false_of_no_l (text : String)
    (hn : 'l' ∉ text.toList) :
    text.endsWith ",terminal]" = false := by
  cases h : text.endsWith ",terminal]" with
  | false => rfl
  | true =>
      have hs := (string_endsWith_iff text ",terminal]").mp h
      have hm : 'l' ∈ ",terminal]".toList := by decide
      exact (hn (hs.subset hm)).elim

theorem resetStart_continue_no_l (p : Parity) :
    'l' ∉ (labelSpell (.resetStart p .continueKey)).toList := by
  change 'l' ∉
    ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "continue" ++ "]").toList
  simp only [String.toList_append, List.mem_append, not_or]
  refine ⟨⟨⟨⟨(by decide), ?_⟩, (by decide)⟩, (by decide)⟩, (by decide)⟩
  cases p <;> decide

theorem resetStart_terminal_true (p : Parity) :
    terminalPort (some (.resetStart p .terminalKey)) = true := by
  have hpre :
      (labelSpell (.resetStart p .terminalKey)).startsWith
        "c43-r1-reset-start[" = true := by
    change
      ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "terminal" ++ "]").startsWith
        "c43-r1-reset-start[" = true
    simp only [String.append_assoc]
    exact startsWith_append_self _ _
  have hsuff :
      (labelSpell (.resetStart p .terminalKey)).endsWith ",terminal]" = true := by
    change
      ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "terminal" ++ "]").endsWith
        ",terminal]" = true
    have hlit : "," ++ ("terminal" ++ "]") = ",terminal]" := by decide
    calc
      _ = (("c43-r1-reset-start[" ++ paritySpell p) ++ ",terminal]").endsWith
          ",terminal]" := by
        simp only [String.append_assoc, hlit]
      _ = true := endsWith_append_self _ _
  change
    ((labelSpell (.resetStart p .terminalKey)).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p .terminalKey)).endsWith ",terminal]") = true
  rw [hpre, hsuff]
  rfl

theorem resetStart_continue_false (p : Parity) :
    terminalPort (some (.resetStart p .continueKey)) = false := by
  change
    ((labelSpell (.resetStart p .continueKey)).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p .continueKey)).endsWith ",terminal]") = false
  rw [endsWith_false_of_no_l _ (resetStart_continue_no_l p)]
  exact Bool.and_false _

theorem append_no_l (a b : String)
    (ha : 'l' ∉ a.toList) (hb : 'l' ∉ b.toList) :
    'l' ∉ (a ++ b).toList := by
  intro h
  have h' : 'l' ∈ a.toList ++ b.toList := by
    simpa only [String.toList_append] using h
  rcases List.mem_append.mp h' with h' | h'
  · exact ha h'
  · exact hb h'

theorem resetStart_dormant_no_l (p : Parity) (s : State) :
    'l' ∉ (labelSpell (.resetStart p (.dormant s))).toList := by
  have hp : 'l' ∉ (paritySpell p).toList := by
    cases p <;> decide
  have hhead : 'l' ∉ ("c43-r1-reset-start[" ++ paritySpell p).toList :=
    append_no_l _ _ (by decide) hp
  have hcomma : 'l' ∉
      (("c43-r1-reset-start[" ++ paritySpell p) ++ ",").toList :=
    append_no_l _ _ hhead (by decide)
  have hkey : 'l' ∉ ("dormant-" ++ sourceName s).toList :=
    append_no_l _ _ (by decide) (sourceName_no_l s)
  change 'l' ∉
    (((("c43-r1-reset-start[" ++ paritySpell p) ++ ",") ++
      ("dormant-" ++ sourceName s)) ++ "]").toList
  exact append_no_l _ _ (append_no_l _ _ hcomma hkey) (by decide)

theorem resetStart_dormant_false (p : Parity) (s : State) :
    terminalPort (some (.resetStart p (.dormant s))) = false := by
  change
    ((labelSpell (.resetStart p (.dormant s))).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p (.dormant s))).endsWith ",terminal]") = false
  rw [endsWith_false_of_no_l _ (resetStart_dormant_no_l p s)]
  exact Bool.and_false _

theorem terminalPort_iff (o : Option Label) :
    terminalPort o = true ↔ ∃ p, o = some (.resetStart p .terminalKey) := by
  cases o with
  | none => simp [terminalPort]
  | some l =>
    cases l with
    | north n =>
      have hfalse : terminalPort (some (.north n)) = false := by
        change
          ((northPortSpell n).startsWith "c43-r1-reset-start[" &&
            (northPortSpell n).endsWith ",terminal]") = false
        rw [northPortSpell_not_reset n]
        rfl
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p, h⟩
        have h' : (.north n : Label) =
            .resetStart p .terminalKey := Option.some.inj h
        cases h'
    | guide p s g =>
      have hfalse : terminalPort (some (.guide p s g)) = false := by
        change
          ((guidePortSpell p s g).startsWith "c43-r1-reset-start[" &&
            (guidePortSpell p s g).endsWith ",terminal]") = false
        rw [guidePortSpell_not_reset p s g]
        rfl
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p', h⟩
        have h' : (.guide p s g : Label) =
            .resetStart p' .terminalKey := Option.some.inj h
        cases h'
    | resetStart p k =>
      cases k with
      | terminalKey =>
        rw [resetStart_terminal_true p]
        constructor
        · intro _
          exact ⟨p, rfl⟩
        · intro _
          rfl
      | continueKey =>
        rw [resetStart_continue_false p]
        constructor
        · intro h
          cases h
        · rintro ⟨p', h⟩
          have h' : (.resetStart p .continueKey : Label) =
              .resetStart p' .terminalKey := Option.some.inj h
          cases h'
      | dormant s =>
        rw [resetStart_dormant_false p s]
        constructor
        · intro h
          cases h
        · rintro ⟨p', h⟩
          have h' : (.resetStart p (.dormant s) : Label) =
              .resetStart p' .terminalKey := Option.some.inj h
          cases h'

/-- On typed PROBE labels the String detector recognizes exactly guide-fork and
terminal-reset faces. This is a label grammar theorem, with no stock enumeration. -/
theorem terminalFork_physicalSpell_iff (t : PhysicalTile 3 Label) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell t) = true ↔
      (∃ p s, t xm = some (.guide p s .fork)) ∧
      (∃ p, t yp = some (.resetStart p .terminalKey)) := by
  have heq : Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell t) =
      (forkPrefix (t xm) && terminalPort (t yp)) := by
    cases hx : t xm <;> cases hy : t yp <;>
      simp only [Tile.Construction.Prefix.InventoryRepair.terminalFork, physicalSpell, hx, hy,
          Option.map_none,
        Option.map_some, forkPrefix, terminalPort] <;> rfl
  rw [heq, Bool.and_eq_true, forkPrefix_iff, terminalPort_iff]

/-- A decision fork is selected precisely when its transition completes with borrow. -/
theorem terminalFork_finalFork_iff (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell (forkTile p s b)) = true ↔
      (step s b).2 = .done true := by
  rw [terminalFork_physicalSpell_iff]
  simp [fork_guide_bond, fork_reset_port]

open Tile.Construction.Prefix.ProbeStore Tile.Construction.Prefix.ProbeNativeReturn

open Tile.Construction.Prefix.ProbeStationShift

theorem noReset_tile2 (d₁ d₂ : Direction 3) (n₁ n₂ : NorthPort) :
    NoReset (tile2 d₁ (.north n₁) d₂ (.north n₂)) := by
  intro e p k
  simp only [tile2]
  split_ifs <;> simp

theorem noReset_reader (p : Parity) (s : State) (b : Bool)
    (r : ReaderRole) : NoReset (rawTile p s b r) := by
  intro e p' k
  cases r <;> simp only [rawTile] <;> split_ifs <;> simp

theorem noReset_return (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : NoReset (returnTile p s b i) := by
  intro e p' k
  simp only [returnTile]
  split_ifs <;> simp

theorem noReset_shiftedReturn (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : NoReset (shiftedReturnTile p s b i) := by
  intro e p' k
  simp only [shiftedReturnTile]
  split_ifs <;> simp [noReset_return p s b i e p' k]

theorem noReset_shiftedStore (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReset t) :
    NoReset (shiftedStoreTile p s b q t) := by
  intro e p' k
  simp only [shiftedStoreTile]
  split_ifs <;> simp [ht e p' k]

theorem noReset_nativeLo (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReset t) :
    NoReset (nativeLoTile p s b q t) := by
  intro e p' k
  simp only [nativeLoTile]
  split_ifs <;> simp [ht e p' k]

theorem noReset_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoReset x.2 := by
  cases p <;>
    simp [rawStorePiece, startTile, startSecondTile, bridgeStartTile,
      northCornerTile, northRunTile, evenTerminal, oddTerminal, noReset_tile2] <;>
    aesop (add safe apply noReset_tile2)

theorem noReset_shiftedStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedStorePiece p s b, NoReset x.2 := by
  intro x hx
  simp only [shiftedStorePiece, List.mem_flatMap] at hx
  obtain ⟨⟨q,t⟩, ht, hx⟩ := hx
  have hclean := noReset_shiftedStore p s b q t (noReset_rawStorePiece p s b _ ht)
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact noReset_tile2 _ _ _ _
    · exact hclean
  · subst x; exact hclean

theorem noReset_shiftedReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedReturnPiece p s b, NoReset x.2 := by
  intro x hx
  simp only [shiftedReturnPiece, List.mem_flatMap] at hx
  obtain ⟨i, _, hx⟩ := hx
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact noReset_shiftedReturn p s b i
    · exact noReset_tile2 _ _ _ _
  · subst x; exact noReset_shiftedReturn p s b i

theorem noReset_shiftedLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedLoTail p s b, NoReset x.2 := by
  cases p <;> simp [shiftedLoTail, evenLoTail, oddLoTail, noReset_tile2]

/-- Before the final singleton, source roles expose only north/guide labels;
in particular, they cannot carry any typed reset port on the race face. -/
theorem stationPrefix_yp_ne_resetStart (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ stationPrefix p s b)
    (p' : Parity) (k : ResetKey) : x.2 yp ≠ some (.resetStart p' k) := by
  simp only [stationPrefix, nativePiece, List.mem_append] at hx
  rcases hx with (((hr | hs) | hret) | hlo) | hg
  · simp only [readerPiece, List.mem_map] at hr
    obtain ⟨r, _, rfl⟩ := hr
    exact noReset_reader p s b r yp p' k
  · exact noReset_shiftedStorePiece p s b x hs yp p' k
  · exact noReset_shiftedReturnPiece p s b x hret yp p' k
  · simp only [List.mem_map] at hlo
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := hlo
    exact noReset_nativeLo p s b q t (noReset_shiftedLoTail p s b _ ht) yp p' k
  · simp only [Tile.Construction.Prefix.ProbeGuide.guidePiece, List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    simp only [Tile.Construction.Prefix.ProbeGuide.guideTile]
    split_ifs <;> simp

/-- Exact semantic meaning of the physical detector on each source occurrence. -/
theorem terminalFork_stringFamily_gen_iff (i : Tile.Construction.Prefix.ProbeFamily.StationIndex) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork
        (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) = true ↔
      IsTerminalStationRole i := by
  rcases i with ⟨⟨p, s, b⟩, j⟩
  change Tile.Construction.Prefix.InventoryRepair.terminalFork
    (physicalSpell (Tile.Construction.Prefix.ProbeFamily.stationTile ⟨(p,s,b),j⟩)) = true ↔ _
  by_cases hj : j = finalForkIndex p s b
  · subst j
    simp [IsTerminalStationRole, stationTile_finalFork, terminalFork_finalFork_iff]
  · have hval : j.val ≠ (stationPrefix p s b).length := by
      intro h
      apply hj
      apply Fin.ext
      exact h
    have hlt : j.val < (stationPrefix p s b).length := by
      have hjlt := j.isLt
      change j.val < (stationPrefix p s b ++ [(pos 31 1 0, forkTile p s b)]).length at hjlt
      simp only [List.length_append, List.length_singleton] at hjlt
      omega
    have heq : (stationPiece p s b)[j.val]'j.isLt =
        (stationPrefix p s b)[j.val]'hlt := by
      exact List.getElem_append_left (as := stationPrefix p s b)
        (bs := [(pos 31 1 0, forkTile p s b)]) hlt
    have hno := stationPrefix_yp_ne_resetStart p s b
      ((stationPrefix p s b)[j.val]'hlt) (List.getElem_mem hlt)
    simp only [IsTerminalStationRole, hj, false_and, iff_false]
    intro h
    obtain ⟨p', hp'⟩ := (terminalFork_physicalSpell_iff _).mp h |>.2
    change ((stationPiece p s b)[j.val]'j.isLt).2 yp = _ at hp'
    rw [heq] at hp'
    exact hno p' .terminalKey hp'

/-- Selected semantic occurrences receive exactly the side-zero face repair. -/
theorem repair_terminal (i : Tile.Construction.Prefix.ProbeFamily.StationIndex)
    (hi : IsTerminalStationRole i) :
    repair (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) =
      Tile.Construction.Prefix.InventoryRepair.sideZeroFork
          (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) := by
  simp [repair, (terminalFork_stringFamily_gen_iff i).mpr hi]

end Tile.Construction.FrameZero.ProbeSemantics



end

-- source: Tile.Construction.FrameZero.Core
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Core

open Tile.Checker.FiniteSingletonTrace

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Tile.Construction.Prefix.OddFamily.stringFamily.stock ∪
      (Tile.Construction.Prefix.WorkingReset.family.stock ∪
        (Tile.Construction.Prefix.Return.family.stock ∪
          (Tile.Construction.Prefix.SealLN.family.stock ∪
            (Tile.Construction.FrameZero.Probe.stationFamily.stock ∪
              Tile.Construction.FrameZero.Probe.resetFamily.stock)))) := by
  simp only [coreFamily, Tile.Construction.Family.Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      t ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨
      t ∈ Tile.Construction.Prefix.Return.family.stock ∨
      t ∈ Tile.Construction.Prefix.SealLN.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Core



end

-- source: Tile.Construction.Probe.ForkIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Probe.P5StructuralForkIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

open Tile.Construction.FrameZero.ProbeSemantics

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The terminal successor determines all six source faces, independently
of the predecessor state or input bit. -/
theorem terminal_fork_physical (p : Parity) (s : State) (b : Bool)
    (hn : (step s b).2 = .done true) :
    physicalSpell (forkTile p s b) = sourceFork p := by
  unfold physicalSpell forkTile
  rw [hn]
  cases p <;> funext d
  all_goals
    rcases d with ⟨k, sign⟩
    fin_cases k <;> cases sign <;> rfl

/-- The actual source generator at any selected occurrence equals the
design's raw source-role fork; repeated source indices are not assumed unique. -/
theorem terminal_gen_physical (i : Tile.Construction.Prefix.ProbeFamily.StationIndex)
    (hi : IsTerminalStationRole i) :
    Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i = sourceFork i.1.1 := by
  rcases i with ⟨⟨p, s, b⟩, k⟩
  rcases hi with ⟨hk, hn⟩
  change k = finalForkIndex p s b at hk
  subst k
  change physicalSpell
    (Tile.Construction.Prefix.ProbeFamily.stationTile ⟨(p, s, b), finalForkIndex p s b⟩) = _
  rw [stationTile_finalFork]
  exact terminal_fork_physical p s b hn

/-- This is the installed structural station generator, including its
existing side-zero repair, followed by the catalog's actual framing. -/
theorem framed_terminal_gen_eq_oldFork (j : Fin 4)
    (i : Tile.Construction.Prefix.ProbeFamily.StationIndex) (hi : IsTerminalStationRole i) :
    Tile.Construction.Frames.Frozen.tile j (Tile.Construction.FrameZero.Probe.stationFamily.gen i) =
      oldFork j i.1.1 := by
  change Tile.Construction.Frames.Frozen.tile j
    (Tile.Construction.FrameZero.Probe.repair (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen
        i)) = _
  rw [repair_terminal i hi, terminal_gen_physical i hi]
  rfl

end Tile.Construction.Probe.P5StructuralForkIdentity



end

section

set_option autoImplicit false

namespace Tile.Construction.Probe.P5FramedStationGuide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.FrameZero.ProbeSemantics

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- A legal strict prefix of END with borrow=true. This is a semantic stock
witness, not a claim that a seed-fed execution reaches the state. -/
def terminalPredecessor : State :=
  .ending true ⟨Tile.Construction.Prefix.State.endWord.take 5, by decide⟩

def terminalIndex (p : Bool) : Tile.Construction.Prefix.ProbeFamily.StationIndex :=
  ⟨(p, terminalPredecessor, false), finalForkIndex p terminalPredecessor false⟩

end Tile.Construction.Probe.P5FramedStationGuide



end

-- source: Tile.Construction.Probe.FramedStationGuide
section

set_option autoImplicit false

namespace Tile.Construction.Probe.P5FramedStationGuide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.FrameZero.ProbeSemantics

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem terminal_step : step terminalPredecessor false = (false, .done true) := by
  decide +kernel

theorem terminalIndex_isTerminal (p : Bool) : IsTerminalStationRole (terminalIndex p) := by
  refine ⟨rfl, ?_⟩
  exact congrArg Prod.snd terminal_step

/-- oldFork is DEFINED as frame-after-sideZeroFork, exactly the order of the
actual installed structural station. There is no alternative tag order here. -/
theorem terminal_gen_eq_oldFork (j : Fin 4) (p : Bool) :
    (Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Probe.stationFamily).gen
        (terminalIndex p) =
      oldFork j p := by
  exact P5StructuralForkIdentity.framed_terminal_gen_eq_oldFork j (terminalIndex p)
    (terminalIndex_isTerminal p)

theorem oldFork_mem_framed_station (j : Fin 4) (p : Bool) :
    oldFork j p ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Probe.stationFamily).stock := by
  rw [← terminal_gen_eq_oldFork j p]
  exact Tile.Construction.Family.Family.gen_mem_stock _ _

end Tile.Construction.Probe.P5FramedStationGuide



end

-- source: Tile.Construction.FrameZero.Base
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BStructural

open Tile.Checker.FiniteSingletonTrace

/-- Physical stock of the source union, with the same right association as
the family constructor. This exposes component provenance to the catalog. -/
theorem base_stock : base.stock =
    Tile.Construction.FrameZero.Seed.family.stock ∪
      (Tile.Construction.FrameZero.Drop.family.stock ∪
          Tile.Construction.FrameZero.Core.coreFamily.stock) := by
  simp only [base, Tile.Construction.Family.Family.stock_union]

/-- A source-base tile comes from the seed, one of the DROP writers, or the
six-component core. This membership interface does not require disjointness. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ Tile.Construction.FrameZero.Seed.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Drop.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock := by
  simp only [base_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Z10BStructural



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem oldFork_mem_framed_base_proof (j : Fin 4) (p : Bool) :
    oldFork j p ∈ (Tile.Construction.Frames.Frozen.family j Z10BStructural.base).stock := by
  have h := Tile.Construction.Probe.P5FramedStationGuide.oldFork_mem_framed_station j p
  rw [Tile.Construction.Frames.Frozen.stock_family] at h ⊢
  obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨u, ?_, hut⟩
  rw [Z10BStructural.mem_base_stock]
  refine Or.inr (Or.inr ?_)
  rw [Tile.Construction.FrameZero.Core.mem_core_stock]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))

end Tile.Construction.FrameZero.ApexSeamRepair



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.FrameZero in
open Tile.Construction.FrameZero.ApexSeamRepair in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign in
theorem solution :
    ∀ (j : Fin 4) (p : Bool),
    oldFork j p ∈ (Tile.Construction.Frames.Frozen.family j Z10BStructural.base).stock :=
  @Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base_proof
end
