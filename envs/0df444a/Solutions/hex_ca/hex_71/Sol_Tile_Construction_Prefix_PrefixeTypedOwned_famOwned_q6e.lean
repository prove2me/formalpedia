-- Prove2me | solution 1 for Tile.Construction.Prefix.PrefixeTypedOwned.famOwned_q6e
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:52:08.115995+00:00
-- url     : https://prove2.me/submissions/88fa27f5-d0fa-4473-9b15-069a386a23a6

import Definitions.hex_f9.hex_83.Def_Tile_Construction_Prefix_PrefixeTypedEven
import Theorems.hex_3c.hex_6e.Thm_Tile_Construction_Prefix_PrefixeTypedProbe_probe_label_off
import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
import Theorems.hex_4f.hex_a5.Thm_Tile_Construction_Prefix_PrefixeTypedProbe_reset_off

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.NorthStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NorthStationHeads

/-- The character list of a head of `H` is in `HL`. -/
theorem mem_of_map {H : List String} {HL : List (List Char)} (hH : H.map String.toList = HL)
    {s : String} (hs : s ∈ H) : s.toList ∈ HL := by
  rw [← hH]
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- A stem prefix-incomparable with every character list of `HL` is prefix-incomparable with
every head of `H` (the unfolded `Tile.Construction.Family.OwnedCore.Sep p H`). -/
theorem sep_of_charSep {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) {p : String}
    (h : ∀ c ∈ HL, ¬ p.toList <+: c ∧ ¬ c <+: p.toList) :
    ∀ s ∈ H, ¬ p.toList <+: s.toList ∧ ¬ s.toList <+: p.toList :=
  fun _ hs => h _ (mem_of_map hH hs)

/-- The strings of character lists have those character lists. -/
theorem map_toList_ofList : ∀ L : List (List Char), (L.map String.ofList).map String.toList = L
  | [] => rfl
  | c :: L => by rw [List.map_cons, List.map_cons, String.toList_ofList, map_toList_ofList L]

/-- Two string lists with the same character lists are equal. -/
theorem eq_of_map_toList {H H' : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) (hH' : H'.map String.toList = HL) : H = H' :=
  List.map_injective_iff.mpr (fun _ _ h => String.toList_injective h)
    (hH.trans hH'.symm)

end Tile.Construction.Prefix.NorthStationHeads



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Prefix.PrefixeTypedOff
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedOff

/-- A string that is `String.ofList` of a separating stem is `Off`. -/
theorem off_of_sep (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : SepC pc) :
    Off p := by
  intro rest c hc hpre
  subst hp
  rw [String.toList_ofList] at hpre
  obtain ⟨h1, h2⟩ := h c hc
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append pc rest) with h' | h'
  · exact h2 h'
  · exact h1 h'

/-- `Off` is stable under appending. -/
theorem Off.append {ℓ : String} (h : Off ℓ) (x : String) : Off (ℓ ++ x) := by
  intro rest c hc hpre
  rw [String.toList_append, List.append_assoc] at hpre
  exact h _ c hc hpre

/-- The label itself has no fine odd head. -/
theorem Off.clear {ℓ : String} (h : Off ℓ) : ∀ c ∈ oddHeadsC, ¬ c <+: ℓ.toList := by
  intro c hc hpre
  apply h [] c hc
  rw [List.append_nil]
  exact hpre

/-- `Off` survives every frozen frame (a frame only appends its suffix). -/
theorem Off.frame {ℓ : String} (h : Off ℓ) (j : Fin 4) :
    ∀ c ∈ oddHeadsC, ¬ c <+: (Tile.Construction.Frames.Frozen.label j ℓ).toList :=
  (h.append (Tile.Construction.Frames.Frozen.suffix j)).clear

/-- **The wrapped heads of the list are the wrapper followed by a head of the list**; no head
is a prefix of the wrapper. -/
theorem wrap_fact : ∀ c ∈ oddHeadsC,
    ¬ c <+: wrapC ∧ (wrapC <+: c → c.drop 16 ∈ oddHeadsC) := by
  decide +kernel

theorem wrapC_length : wrapC.length = 16 := by decide

/-- **`Off` survives the `z9-down[z9-down[ … ]]` wrapper.** -/
theorem Off.wrap {ℓ : String} (h : Off ℓ) : Off ("z9-down[z9-down[" ++ ℓ ++ "]]") := by
  have hz : ("z9-down[z9-down[" : String) = String.ofList wrapC := by rfl
  intro rest c hc hpre
  rewrite [hz, String.toList_append, String.toList_append, String.toList_ofList] at hpre
  simp only [List.append_assoc] at hpre
  obtain ⟨hn, hw⟩ := wrap_fact c hc
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append wrapC _) with h' | h'
  · exact hn h'
  · have hmem := hw h'
    obtain ⟨t, rfl⟩ := h'
    have hd : (wrapC ++ t).drop 16 = t := by
      rw [← wrapC_length, List.drop_left]
    rw [hd] at hmem
    exact h _ t hmem ((List.prefix_append_right_inj wrapC).mp hpre)

end Tile.Construction.Prefix.PrefixeTypedOff



end

-- source: Tile.Construction.Prefix.PrefixeTypedEven
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail (markerPiece markerTile markerIncoming markerOutgoing)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

/-- **An even north port is spelled outside the fine odd namespace.** -/
theorem north_off (g : NorthPort) (h : NorthEven g) : Off (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthEven] at h
    subst h
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             repeat (first
                 | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                 (by decide +kernel)))
                 | apply Off.append))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthEven] at h
    subst h
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             repeat (first
                 | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                 (by decide +kernel)))
                 | apply Off.append))))))

theorem backwriteIn_off : Off Tile.Construction.Prefix.EvenStation.backwriteIn := by
  show Off "c43-r1-Q6SER[backwrite,e,in]"
  ((
      exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
          (by decide +kernel)))

theorem backwriteResume_off : Off Tile.Construction.Prefix.EvenStation.backwriteResume := by
  show Off "c43-r1-Q6SER[backwrite,e,resume]"
  ((
      exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
          (by decide +kernel)))

theorem backwriteEdge_off (i : Nat) : Off (Tile.Construction.Prefix.EvenStation.backwriteEdge
    i) := by
  show Off ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]")
  ((
      repeat (first
          | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
      exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
          (by decide +kernel)))
          | apply Off.append)))

/-- **The even spelling of an even typed label is outside the fine odd namespace.** -/
theorem evenSpell_off (l : Label) (h : EvenL l) : Off
    (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l with
  | north g => exact north_off g h
  | downDown g =>
    cases g with
    | north g' =>
      show Off ("z9-down[z9-down[" ++ northPortSpell g' ++ "]]")
      exact (north_off g' h).wrap
    | downDown _ => exact False.elim h
    | entryRoute => exact False.elim h
    | guide _ _ _ => exact False.elim h
    | resetStart _ _ => exact False.elim h
    | doubleIn _ _ _ => exact False.elim h
    | doubleOut _ _ _ => exact False.elim h
    | doubleEdge _ _ _ _ => exact False.elim h
    | markIn _ _ => exact False.elim h
    | markEdge _ _ _ => exact False.elim h
    | backwriteIn => exact False.elim h
    | backwriteEdge _ => exact False.elim h
    | backwriteResume => exact False.elim h
  | entryRoute => exact False.elim h
  | guide p s port =>
    replace h : p = false := h
    subst h
    cases port
    · show Off (labelSpell (.guide false s .entrance))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
               repeat (first
                   | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
               exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                   (by decide +kernel)))
                   | apply Off.append))))))
    · rename_i i
      show Off (labelSpell (.guide false s (.edge i)))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
               repeat (first
                   | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
               exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                   (by decide +kernel)))
                   | apply Off.append))))))
    · show Off (labelSpell (.guide false s .fork))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
               repeat (first
                   | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
               exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                   (by decide +kernel)))
                   | apply Off.append))))))
  | resetStart p key =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.resetStart false key))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             repeat (first
                 | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                 (by decide +kernel)))
                 | apply Off.append))))))
  | doubleIn p s b =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.doubleIn false s b))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             repeat (first
                 | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                 (by decide +kernel)))
                 | apply Off.append))))))
  | doubleOut p s b =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.doubleOut false s b))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             repeat (first
                 | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                 (by decide +kernel)))
                 | apply Off.append))))))
  | doubleEdge p s b i =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.doubleEdge false s b i))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             repeat (first
                 | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                 (by decide +kernel)))
                 | apply Off.append))))))
  | markIn p s =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.markIn false s))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             repeat (first
                 | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                 (by decide +kernel)))
                 | apply Off.append))))))
  | markEdge p s i =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.markEdge false s i))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             repeat (first
                 | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
             exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                 (by decide +kernel)))
                 | apply Off.append))))))
  | backwriteIn => exact backwriteIn_off
  | backwriteEdge i => exact False.elim h
  | backwriteResume => exact backwriteResume_off

theorem pure_tile2 {d1 d2 : Direction 3} {g1 g2 : NorthPort} (h1 : NorthEven g1)
    (h2 : NorthEven g2) : PureE (tile2 d1 (.north g1) d2 (.north g2)) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h
  · cases h; exact ⟨_, rfl, h1⟩
  · cases h; exact ⟨_, rfl, h2⟩

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- A pure tile is even. -/
theorem allEven_of_pure {t : PhysicalTile 3 Label} (ht : PureE t) : AllEven t := by
  intro e l h
  obtain ⟨g, rfl, hg⟩ := ht e l h
  exact hg

/-- The double `downlabel` wrapper of a raw north cell is even. -/
theorem allEven_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureE t) :
    AllEven (wrapNative s t) := by
  intro e l h
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := ht e x hx
    exact hg
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, hg⟩ := ht e l h
    exact hg

theorem raw_pure (s : State) (b : Bool) (role : Role) : PureE (rawTile false s b role) := by
  intro e l h
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl⟩

/-- The patched even reader away from the initial LU cell: no entry route. -/
theorem patched_even (s : State) (b : Bool) (role : Role)
    (hc : ¬ (s = State.head ∧ role = Role.lu)) : AllEven (readerTile false s b role) := by
  intro e l h
  unfold Tile.Construction.Prefix.PrefixStructuralReader.readerTile at h
  split_ifs at h with h1 h2 h3
  · exfalso
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h2
    exact hc h2.1
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := raw_pure s b role e x hx
    exact hg
  · obtain ⟨g, rfl, hg⟩ := raw_pure s b role e l h
    exact hg

/-- The direct even reader (native initial LU, patched elsewhere). -/
theorem reader_even (s : State) (b : Bool) (role : Role) :
    AllEven (Tile.Construction.Prefix.EvenStation.reader s b role) := by
  by_cases hc : s = State.head ∧ role = Role.lu
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_pos hc]
    exact allEven_of_pure (raw_pure s b role)
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_neg hc]
    exact patched_even s b role hc

theorem northRun_pure (s : State) (b : Bool) (i : Fin (northRunCount b (step s b).1)) :
    PureE (northRunTile false s b i) := by
  intro e l h
  simp only [northRunTile, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem rawStore_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ rawStorePiece false s b) : PureE t := by
  have hh : ∀ a ∈ rawStorePiece false s b, PureE a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | exact fun _ he => absurd he List.not_mem_nil
      | (intro i hi; exact northRun_pure s b i)
      | (intro e l hl
         try simp only [startTile, bridgeStartTile, northCornerTile,
           Bool.false_eq_true, ↓reduceIte, tile2] at hl
         split_ifs at hl <;> (((cases hl <;> exact ⟨_, rfl, rfl⟩))))
  exact hh (q, t) hm

theorem storeBridge_pure (s : State) (b : Bool) : PureE (storeBridge false s b).2 := by
  intro e l h
  simp only [storeBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStoreTile_pure (s : State) (b : Bool) (q : Position 3)
    {t : PhysicalTile 3 Label} (ht : PureE t) : PureE (shiftedStoreTile false s b q t) := by
  intro e l h
  simp only [shiftedStoreTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStore_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedStorePiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedStorePiece, List.mem_flatMap] at hm
  obtain ⟨⟨q0, t0⟩, h0, hm⟩ := hm
  have ht0 : PureE t0 := rawStore_pure s b q0 t0 h0
  dsimp only at hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact storeBridge_pure s b
    · rw [List.mem_singleton] at hm
      subst hm
      exact shiftedStoreTile_pure s b q0 ht0
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedStoreTile_pure s b q0 ht0

theorem nativeStore_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeStoreTile false s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem double_even (s : State) (b : Bool) :
    ∀ m ∈ Tile.Construction.Prefix.EvenStation.doublePiece s b, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : Tile.Construction.Prefix.EvenStation.doubleTile s b i e = some l := h
  unfold Tile.Construction.Prefix.EvenStation.doubleTile at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem returnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) : PureE (returnTile false s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    PureE (shiftedReturnTile false s b i) := by
  intro e l h
  simp only [shiftedReturnTile] at h
  split_ifs at h
  all_goals first
    | exact returnTile_pure s b i e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem returnBridge_pure (s : State) (b : Bool) : PureE (returnBridge false s b).2 := by
  intro e l h
  simp only [returnBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturn_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedReturnPiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedReturnPiece, List.mem_flatMap] at hm
  obtain ⟨i, -, hm⟩ := hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact shiftedReturnTile_pure s b i
    · rw [List.mem_singleton] at hm
      subst hm
      exact returnBridge_pure s b
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedReturnTile_pure s b i

theorem nativeReturn_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeReturnTile false s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem loTail_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedLoTail false s b) : PureE t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals exact pure_tile2 (by exact rfl) (by exact rfl)

theorem nativeLo_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeLoTile false s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem marker_even (next : State) : ∀ m ∈ markerPiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile false next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem guide_even (next : State) : ∀ m ∈ guidePiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile false next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem firstGuide_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : AllEven t) : AllEven (firstGuideTile false s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem fork_even (s : State) (b : Bool) : AllEven (forkTile false s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem native_even (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b) : AllEven t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r, -, he⟩ := List.mem_map.mp h
    cases he
    exact reader_even s b r
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeStore_even s b q0 (shiftedStore_pure s b _ hm)
  · exact double_even s b _ (mem_ite_nil h)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeReturn_even s b q0 (shiftedReturn_pure s b _ hm)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeLo_even s b q0 (loTail_pure s b q0 t0 hm)

/-- The spelled faces of an even typed tile are `Off`. -/
theorem spellTile_off {t : PhysicalTile 3 Label} (ht : AllEven t) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.spellTile t e = some ℓ) : Off ℓ := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  exact evenSpell_off l (ht e l hl)

/-- The three label shapes of the repaired even BACKWRITE detour.  The predicate is a variable,
so that the case dispatch compares label terms only and never unfolds a spelling. -/
theorem detour_cases (P : String → Prop) (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : P ℓ := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (have he := Option.some.inj h
       subst he
       first
         | exact hin
         | exact hres
         | exact hedge _)

/-- The repaired even BACKWRITE detour is spelled with `backwrite,e,`. -/
theorem detour_off (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : Off ℓ :=
  detour_cases Off backwriteIn_off backwriteResume_off backwriteEdge_off i e ℓ h

/-- **Every face label of every tile of the typed even station is outside the fine odd
namespace.** -/
theorem station_off (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b) (e : Direction 3)
        (ℓ : String)
    (h : t e = some ℓ) : Off ℓ := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_off ?_ e ℓ h
    rcases List.mem_append.mp hsource with hn | hn
    · exact native_even s b q0 t0 hn
    · exact marker_even _ _ (mem_ite_nil hn)
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (mem_ite_nil hm)
    cases he
    exact detour_off i e ℓ h
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_off ?_ e ℓ h
    rcases List.mem_append.mp hsource with hg | hf
    · unfold patchedGuidePiece at hg
      obtain ⟨⟨q1, t1⟩, hm1, he⟩ := List.mem_map.mp hg
      cases he
      exact firstGuide_even s b _ (guide_even _ _ hm1)
    · rw [List.mem_singleton] at hf
      cases hf
      exact fork_even s b

/-- **The stock of the typed even station family is outside the fine odd namespace.** -/
theorem family_off (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (h : t e = some ℓ) : Off ℓ := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact station_off i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

end Tile.Construction.Prefix.PrefixeTypedEven



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Passes.Lift.SpellChars (nameChars)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- A face of a repaired tile is a face of the tile, or its `yp` face tagged `#side0`. -/
theorem repair_face (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ ∃ ℓ0, t Tile.Checker.TreeStock.yp = some ℓ0 ∧ ℓ = ℓ0 ++ "#side0" := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h
    · obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨ℓ0, h0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

/-- **The repaired PROBE station stock is outside the fine odd namespace.** -/
theorem station_off (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Off ℓ := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (physicalSpell (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d = some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases repair_face _ _ _ h with h' | ⟨ℓ0, h', rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact probe_label_off l
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact (probe_label_off l).append _

/-- **Every even seal port is spelled outside the fine odd namespace.** -/
theorem seal_port_off (p : Tile.Construction.Prefix.SealLN.Port) :
    Off (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  cases p with
  | edge ph i =>
    show Off ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString i ++ "]]")
    ((
        repeat (first
            | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
        exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
            (by decide +kernel)))
            | apply Off.append)))
  | forkIn =>
    show Off "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]"
    ((
        exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
            (by decide +kernel)))
  | continuePort =>
    show Off "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]"
    ((
        exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
            (by decide +kernel)))
  | stopPort =>
    show Off "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]"
    ((
        exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
            (by decide +kernel)))
  | originalReset =>
    show Off "c43-r1-reset-start[e,Q6SER-complete]"
    ((
        exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
            (by decide +kernel)))
  | directReturn =>
    show Off "c43-r1-Q6SER-direct-return-even[to-q0]"
    ((
        exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
            (by decide +kernel)))
  | launch => exact probe_label_off (.north (.lo true .head 3))

/-- **The retained even seal stock is outside the fine odd namespace.** -/
theorem seal_off (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock) (d : Direction 3)
        (ℓ : String)
    (h : t d = some ℓ) : Off ℓ := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact seal_port_off p

end Tile.Construction.Prefix.PrefixeTypedProbe



end

-- source: Tile.Construction.Prefix.PrefixeTypedFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

/-- The four typed components of the source union. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock ↔
      t ∈ Tile.Construction.Prefix.EvenStation.family.stock ∨
      t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union]

/-- A tile of frame `j` is the frame image of a source tile. -/
theorem q6eTyped_stock (j : Fin 4) (x : PhysicalTile 3 String) :
    x ∈ (q6eTyped j).stock ↔
      ∃ y ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock,
          Tile.Construction.Frames.Frozen.tile j y = x := by
  change x ∈ (Tile.Construction.Frames.Frozen.family j
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase).stock ↔ _
  rw [Tile.Construction.Frames.Frozen.stock_family, Finset.mem_image]

/-- **Every label of the typed source union is outside the fine odd Q6SER namespace**, and
stays outside whatever is appended. -/
theorem base_off (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock) (d : Direction 3)
        (ℓ : String)
    (h : t d = some ℓ) : Off ℓ := by
  rcases (mem_base_stock t).mp ht with ht | ht | ht | ht
  · exact Tile.Construction.Prefix.PrefixeTypedEven.family_off t ht d ℓ h
  · exact Tile.Construction.Prefix.PrefixeTypedProbe.seal_off t ht d ℓ h
  · exact Tile.Construction.Prefix.PrefixeTypedProbe.station_off t ht d ℓ h
  · exact Tile.Construction.Prefix.PrefixeTypedProbe.reset_off t ht d ℓ h

/-- **No label of `q6eTyped j` begins with a fine odd Q6SER head** (every frame). -/
theorem q6eTyped_clear (j : Fin 4) (x : PhysicalTile 3 String) (hx : x ∈ (q6eTyped j).stock)
    (d : Direction 3) (ℓ : String) (h : x d = some ℓ) :
    ∀ c ∈ oddHeadsC, ¬ c <+: ℓ.toList := by
  obtain ⟨y, hy, rfl⟩ := (q6eTyped_stock j x).mp hx
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (base_off y hy _ ℓ0 h0).frame j

end Tile.Construction.Prefix.PrefixeTypedFamily



end

-- source: Tile.Construction.Family.ExemptWorld
section

set_option autoImplicit false

namespace Tile.Construction.Family.ExemptWorld

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.Construction.Probe.SpellFaithful3

section Local

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Local

section Native

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Simulation (CanonicalTargetCode)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

variable {La : Type} [DecidableEq La]

/-- **Installed family stock**: the image of the v7g family stock under `seamRepairAll`. -/
theorem mem_installed_family_iff (k : Tile.Construction.Labels.Inventory.r5Inventory.Fam)
    (x : PhysicalTile 3 String) :
    x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock ↔
      ∃ y ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock,
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll y = x := by
  change x ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family k).map
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock ↔ _
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- **An installed family tile is a surviving v7g tile of the same family, or the seam key that
replaced an old fork of that family.** -/
theorem mem_installed_family_cases {k : Tile.Construction.Labels.Inventory.r5Inventory.Fam}
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock) :
    (x ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock ∧
        ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p ∧
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p ∈
          (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_family_iff k x).1 hx
  by_cases hd : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

open Tile.Construction.Passes.Tdn.StructJ (globSys t0Tile entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (routeSys mem_stockR)

end Native

end Tile.Construction.Family.ExemptWorld



end

-- source: Tile.Construction.Family.OwnedTdnCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Family.ExemptWorld (OwnedX)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG globSys t0Tile)

open Tile.Construction.Passes.Tdn.RouteJ (GR stockR routeSys)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- A property of labels on every face of an installed family tile, from the same property on
the v7g family and on the output labels of the seam keys replacing its old forks. -/
theorem installed_faces_of_old (k : Inv.Fam) (P : String → Prop)
    (hold : ∀ x ∈ (Inv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ)
    (hseam : ∀ j p, j ≠ 2 → P (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    ∀ x ∈ (InstInv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ := by
  intro x hx d ℓ hxd
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, hj, rfl, hold'⟩
  · exact hold x hx' d ℓ hxd
  · by_cases hd : d = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
    · subst hd
      rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at hxd
      cases hxd
      exact hseam j p hj
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p d hd] at hxd
      exact hold _ hold' d ℓ hxd

end Tile.Construction.Family.OwnedTdnCore



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- **A family free of the presented namespace owns nothing of the source.** -/
theorem famOwned_of_free {Ns : String → Prop} {S : System 3 La}
    {f : PhysicalTile 3 La → PhysicalTile 3 String} {σ : Direction 3 → Direction 3}
    {Dom : PhysicalTile 3 La → Prop} {X : PhysicalTile 3 La → Direction 3 → Prop}
    (hP : Presents Ns f σ Dom X) {k : Inv.Fam} (hF : Free Ns (InstInv.family k)) :
    FamOwned S f σ Dom X k := by
  intro u hu e he x hx hxe hs
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hs
  rw [hℓ] at hxe
  exact (hF x hx _ _ hxe (hP u hu e he ℓ hℓ)).elim

/-- Freeness of the installed family from freeness of the v7g family and of the seam output
labels of the P5 fork replacement
(`Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old`). -/
theorem free_installed_of_old (Ns : String → Prop) (k : Inv.Fam)
    (hold : Free Ns (Inv.family k))
    (hseam : ∀ j p, j ≠ 2 → ¬ Ns (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    Free Ns (InstInv.family k) :=
  Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old k (fun ℓ => ¬ Ns ℓ) hold hseam

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrameZero

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-- The fine heads are the grammar heads `Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`: the
one comparison of the literal list with its grammar. -/
theorem oddHeads_toList : oddHeads.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.oddHeadsL := by
  decide +kernel

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedFrameZero



end

-- source: Tile.Construction.Prefix.PrefixeTypedOwned
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedOwned

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Construction.Prefix.State (State)

/-- **The character head list is the earlier draft's `oddHeads`**: both are the grammar heads
`Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`
(`Tile.Construction.Family.OwnedFrameZero.oddHeads_toList`). -/
theorem oddHeads_eq : oddHeads = oddHeadsC.map String.ofList :=
  Tile.Construction.Prefix.NorthStationHeads.eq_of_map_toList
      Tile.Construction.Family.OwnedFrameZero.oddHeads_toList
    (Tile.Construction.Prefix.NorthStationHeads.map_toList_ofList
        Tile.Construction.Prefix.NorthStationHeads.oddHeadsL)

/-- A label with no head of `oddHeadsC` is outside `HeadIn oddHeads`. -/
theorem not_headIn_of_clear {ℓ : String} (h : ∀ c ∈ oddHeadsC, ¬ c <+: ℓ.toList) :
    ¬ HeadIn oddHeads ℓ := by
  rintro ⟨p, hp, hpre⟩
  rw [oddHeads_eq] at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  rw [String.toList_ofList] at hpre
  exact h c hc hpre

/-- **No label of the typed Q6E family lies under a fine odd Q6SER head.** -/
theorem q6eTyped_free (j : Fin 4) : Free (HeadIn oddHeads) (q6eTyped j) :=
  fun x hx d ℓ h => not_headIn_of_clear (q6eTyped_clear j x hx d ℓ h)

/-- The seam stems against the fine odd heads, by their grammar. -/
theorem seam_charSep_odd : ∀ p ∈ seamStems, ∀ c ∈
    Tile.Construction.Prefix.NorthStationHeads.oddHeadsL,
    ¬ p.toList <+: c ∧ ¬ c <+: p.toList := by
  decide +kernel

/-- The seam stems separate from the fine odd heads. -/
theorem seam_sep_oddHeads : ∀ p ∈ seamStems, Sep p oddHeads := fun p hp =>
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      Tile.Construction.Family.OwnedFrameZero.oddHeads_toList (seam_charSep_odd p hp)

/-- The P5 seam label is outside the fine odd namespace. -/
theorem seam_off_odd (s : Fin 4) (p : Bool) :
    ¬ HeadIn oddHeads (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) :=
  not_headIn_of_stemIn seam_sep_oddHeads (seam_grammar s p)

/-- **The installed family `.q6e j` is free of the fine odd namespace** once the catalogue
entry is the typed family. -/
theorem q6e_installed_free (j : Fin 4) (hrep : Repoint j) :
    Free (HeadIn oddHeads) (InstInv.family (.q6e j)) := by
  have hrep' : Inv.family (.q6e j) = q6eTyped j := hrep
  exact free_installed_of_old (HeadIn oddHeads) (.q6e j)
    (Eq.mpr (congrArg (Free (HeadIn oddHeads)) hrep') (q6eTyped_free j))
    (fun j' p _ => seam_off_odd (j' + 2) p)

variable {La : Type} [DecidableEq La]

/-- **The per-family receiver law of `.q6e j`** for any source presenting only labels of the
fine odd namespace on the non-exempt faces of its domain. -/
theorem famOwned_q6e_proof {S : System 3 La} {f : PhysicalTile 3 La → PhysicalTile 3 String}
    {σ : Direction 3 → Direction 3} {Dom : PhysicalTile 3 La → Prop}
    {X : PhysicalTile 3 La → Direction 3 → Prop}
    (hP : Presents (HeadIn oddHeads) f σ Dom X) (j : Fin 4) (hrep : Repoint j) :
    FamOwned S f σ Dom X (.q6e j) :=
  famOwned_of_free hP (q6e_installed_free j hrep)

end Tile.Construction.Prefix.PrefixeTypedOwned



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.PrefixeTypedOwned in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.ATAM.R5Service (Macro Side) in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.Owned in
open Tile.Construction.Family.OwnedFrameZero in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Prefix.PrefixeTypedFamily in
open Tile.Construction.Prefix.State (State) in
theorem solution :
    ∀ {La : Type} [DecidableEq La] {S : System 3 La} {f : PhysicalTile 3 La → PhysicalTile 3 String}
    {σ : Direction 3 → Direction 3} {Dom : PhysicalTile 3 La → Prop}
    {X : PhysicalTile 3 La → Direction 3 → Prop}
    (hP : Presents (HeadIn oddHeads) f σ Dom X) (j : Fin 4) (hrep : Repoint j),
    FamOwned S f σ Dom X (.q6e j) :=
  @Tile.Construction.Prefix.PrefixeTypedOwned.famOwned_q6e_proof
end
