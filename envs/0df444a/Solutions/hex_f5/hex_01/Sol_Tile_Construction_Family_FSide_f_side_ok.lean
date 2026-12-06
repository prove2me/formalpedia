-- Prove2me | solution 1 for Tile.Construction.Family.FSide.f_side_ok
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:10:13.921136+00:00
-- url     : https://prove2.me/submissions/7c3abbb0-1306-4874-a348-5fc15cb86d3a

import Definitions.hex_27.hex_b4.Def_Tile_Construction_Family_FProbeTdm_grp
import Definitions.hex_8b.hex_73.Def_Tile_Construction_Family_FSideHeadsL
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp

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

-- source: Tile.Construction.Travel.TrvStation
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn

open Tile.Construction.Travel.TrvGuide

theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Travel.TrvStation



end

-- source: Tile.Construction.Travel.TrvFamily
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_trvFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ trvFamily.stock ↔
      t ∈ Tile.Construction.Travel.TrvStation.stationFamily.stock ∨
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  simp only [trvFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Travel.TrvFamily



end

-- source: Tile.Construction.Passes.Tdm.PassFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.PassFamily

open Tile.ATAM Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

namespace Guide

open Tile.Construction.Passes.Tdm.GuideFamily

open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint)

end Guide

open Tile.Construction.Passes.Tdm.StationShear

open Tile.Construction.Passes.Tdm.ForkFamily

open Tile.Construction.Passes.Tdm.RouteShear

theorem component_stock :
    componentFamily.stock =
      ((shearedStationFamily.stock ∪ Guide.family.stock) ∪ forkFamily.stock) ∪
        shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Passes.Tdm.PassFamily



end

-- source: Tile.Construction.Family.F0Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdn

open Tile.ATAM Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Station

open Tile.Construction.Passes.Tdn.GuideFork

open Tile.Construction.Passes.Tdn.Route

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Family.F0Tdn



end

-- source: Tile.Construction.Family.ApexSeamF0GuideFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Family.ApexSeamF0GuideFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The guide-fork argument of a TRV guide port begins with `TRV.`. -/
theorem trv_stateName_head (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV." ++ r := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q c => exact ⟨"q" ++ toString c, by
      rw [← String.append_assoc]; exact congrArg (· ++ toString c) (by decide)⟩
  | header m => cases m
                · exact ⟨"HD", by decide⟩
                · exact ⟨"HT", by decide⟩
  | final k => exact ⟨"END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, by
      rw [← String.append_assoc]
      exact congrArg (· ++ Tile.Construction.Travel.TrvControl.renderFinalKey k) (by decide)⟩

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

end Tile.Construction.Family.ApexSeamF0GuideFree



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem lastChar_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) :
    lastChar (label j ℓ) = some (digit j) := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

theorem penult_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) : penult (label j ℓ) = some 'F' := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem penult_side (a : String) (j : Fin 4) :
    penult (a ++ ("#side" ++ toString j.val)) = some 'e' := by
  rw [penult_append _ (by fin_cases j <;> decide)]
  fin_cases j <;> rfl

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.Family.FChainStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.FChain

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads)

/-- `String.intercalate` with a literal first field: the first field leads. -/
theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

/-- Two leading fields. -/
theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r := by
  obtain ⟨r, hr⟩ := intercalate_head b fs
  exact ⟨r, by rw [String.intercalate_cons_cons, hr, String.append_assoc, String.append_assoc,
    String.append_assoc]⟩

end Tile.Construction.Family.FChain



end

-- source: Tile.Construction.Family.FSideStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.FSide

open Tile.Construction.Family.OwnedCore

theorem Pre.intro {p ℓ : String} (hs : Sep p H) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

theorem Stem.lit {ℓ : String} (h : Pre ℓ) : Stem ℓ := by
  obtain ⟨p, hs, t, ht⟩ := h
  refine ⟨p, String.ofList t, hs, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem Stem.ok {ℓ : String} (h : Stem ℓ) : OK ℓ := Or.inl h

/-- A key suffix whose penultimate character is neither `F` nor `e` gives the second branch. -/
theorem suffix_okS (a b : String) (hlen : 2 ≤ b.toList.length)
    (hp : Tile.Construction.Family.ProbeTailOwnStrings.penult b ≠ some 'F')
    (he : Tile.Construction.Family.ProbeTailOwnStrings.penult b ≠ some 'e') : OK (a ++ b) := by
  right
  constructor
  · intro j hj l hl
    have hh := congrArg Tile.Construction.Family.ProbeTailOwnStrings.penult hl
    rw [Tile.Construction.Family.ProbeTailOwnStrings.penult_append a hlen,
        Tile.Construction.Family.ProbeTailOwnStrings.penult_label hj] at hh
    exact hp hh
  · intro c k hc
    have hh := congrArg Tile.Construction.Family.ProbeTailOwnStrings.penult hc
    rw [Tile.Construction.Family.ProbeTailOwnStrings.penult_append a hlen,
        Tile.Construction.Family.ProbeTailOwnStrings.penult_side] at hh
    exact he hh

/-- A label ending in a mode letter gives the second branch. -/
theorem mode_okS (s : String)
    (hm : Tile.Construction.Family.ProbeTailOwnStrings.lastChar s = some 'D' ∨
        Tile.Construction.Family.ProbeTailOwnStrings.lastChar s = some 'T') :
    OK s := by
  right
  constructor
  · intro j hj l he
    have hh := congrArg Tile.Construction.Family.ProbeTailOwnStrings.lastChar he
    rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_label hj] at hh
    rcases hm with hm | hm <;> rw [hm] at hh <;>
      fin_cases j <;> simp [Tile.Construction.Family.ProbeTailOwnStrings.digit] at hh hj
  · intro c k hc
    have hh := congrArg Tile.Construction.Family.ProbeTailOwnStrings.lastChar hc
    rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by fin_cases k <;> decide)]
        at hh
    rcases hm with hm | hm <;> rw [hm] at hh <;> revert hh <;> fin_cases k <;> decide

/-- Two leading fields. -/
theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r :=
  Tile.Construction.Family.FChain.intercalate_head2 a b fs

end Tile.Construction.Family.FSide



end

-- source: Tile.Construction.Family.FProbeHeadsL
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.OwnedCore

theorem H_toList : H.map String.toList = HL := by decide +kernel

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FSideHeadsL
section

set_option autoImplicit false

namespace Tile.Construction.Family.FSide

open Tile.Construction.Family.OwnedCore

/-- The character-list heads, from the PROBE copy's check
(`Tile.Construction.Family.FProbe.H_toList`): both modules read the same head list
`Tile.Construction.Family.ProbeTailFCombinedTransport.heads`. -/
theorem H_toList : H.map String.toList = HL := Tile.Construction.Family.FProbe.H_toList

/-- Separation of a stem from the heads, read on character lists. -/
theorem sep_of_list {p : String} {a : List Char} (hp : p.toList = a) (hs : SepL a HL) :
    Sep p H := by
  intro h hh
  have hm : h.toList ∈ HL := by
    rw [← H_toList]
    exact List.mem_map_of_mem hh
  rw [hp]
  exact hs _ hm

end Tile.Construction.Family.FSide



end

-- source: Tile.Construction.Family.FSideLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FSideLft

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

theorem stem_append {s : String} (h : PStem s) (x : String) :
    PStem (s ++ x) := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact ⟨pre, rest ++ x, hp, String.append_assoc ..⟩

theorem stem_mixed {s : String} (h : PStem s) : Mixed s :=
  Or.inl h

/-- The source-name root is structural; this is not an enumeration of the 161 states. -/
theorem lft_stateName_head (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    ∃ r, Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s = "LFT1." ++ r := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  cases Tile.Construction.Passes.Lift.Lft1Control.stateName s with
  | q c =>
      exact ⟨"q" ++ toString c, by
        rw [← String.append_assoc]
        exact congrArg (· ++ toString c) (by decide)⟩
  | header => exact ⟨"H", by decide⟩
  | final k =>
      exact ⟨"END." ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k, by
        rw [← String.append_assoc]
        exact congrArg (· ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k)
            (by decide)⟩

/-- Every north17 label separates from `HProbe`: at the shared role/parity prefix the source
state root is `LFT1.`, whereas every matching PROBE head has root `PROBE6.`. -/
theorem northPort_stem (g : NorthPort) : PStem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
      obtain ⟨r, hr⟩ := lft_stateName_head s
      cases p <;>
        (dsimp only [northPortSpell, northBase,
          Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
         simp only [hr, ← String.append_assoc, String.reduceAppend]
         ((
             repeat (first
                 | (exact Tile.Construction.Family.FSide.Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                exact Tile.Construction.Family.FSide.Pre.intro
                                                                    (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                    (List.prefix_refl _)))))
                 | apply stem_append))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
      | returnPath tr e | bridge tr e o =>
      obtain ⟨p, current, readBit, writtenBit, next⟩ := tr
      obtain ⟨r, hr⟩ := lft_stateName_head current
      cases p <;>
        (dsimp only [northPortSpell, northBase, transitionTuple,
          Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
         simp only [hr, ← String.append_assoc, String.reduceAppend]
         ((
             repeat (first
                 | (exact Tile.Construction.Family.FSide.Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                exact Tile.Construction.Family.FSide.Pre.intro
                                                                    (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                    (List.prefix_refl _)))))
                 | apply stem_append))))

theorem guidePort_stem (p : Parity) (q : State) (g : GuidePort) :
    PStem (guidePortSpell p q g) := by
  obtain ⟨r, hr⟩ := lft_stateName_head q
  cases g <;> cases p <;>
    (dsimp only [guidePortSpell, paritySpell]
     simp only [hr, ← String.append_assoc, String.reduceAppend]
     ((
         repeat (first
             | (exact Tile.Construction.Family.FSide.Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FSide.Pre.intro
                                                                (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _)))))
             | apply stem_append))))

/-- The four reset-token forms are `LFT1D`, `LFT1T`, `dormant-bad`, or
`dormant-LFT1.…`; all separate from the corresponding PROBE reset heads. -/
theorem resetStartSpell_stem (p : Parity) (q : State) :
    PStem (resetStartSpell p q) := by
  obtain ⟨r, hr⟩ := lft_stateName_head q
  cases p <;>
    (dsimp only [resetStartSpell, paritySpell]
     simp only [← String.append_assoc, String.reduceAppend]
     apply stem_append
     dsimp only [resetTokenSpell]
     split <;> (try rw [hr]) <;>
       simp only [← String.append_assoc, String.reduceAppend] <;>
       ((
           repeat (first
               | (exact Tile.Construction.Family.FSide.Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                  (List.prefix_refl _)))))
               | apply stem_append))))

theorem resetStart_stem (p : Parity) (k : RouteKey) :
    PStem (resetStart p k) := by
  cases p <;> cases k <;>
    (dsimp only [resetStart, routeKeyName, paritySpell]
     simp only [← String.append_assoc, String.reduceAppend]
     ((
         repeat (first
             | (exact Tile.Construction.Family.FSide.Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FSide.Pre.intro
                                                                (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _)))))
             | apply stem_append))))

/-- The complete source key is a nonclosed, unframed suffix, regardless
    of the possibly colliding reset/edge prefix or the parameter fields. -/
theorem keyed_source (k : RouteKey) (base : String) :
    Mixed (keyed k base) := by
  cases k with
  | D =>
      simpa only [keyed, routeKeyName, String.append_assoc,
        String.reduceAppend] using
        (Tile.Construction.Family.FSide.suffix_okS base "#LFT1D"
          (by decide) (by decide) (by decide))
  | T =>
      simpa only [keyed, routeKeyName, String.append_assoc,
        String.reduceAppend] using
        (Tile.Construction.Family.FSide.suffix_okS base "#LFT1T"
          (by decide) (by decide) (by decide))

/-- No unfolding of fields or intercalation is required. -/
theorem routeLabel_source (k : RouteKey)
    (family : String) (fields : List String) :
    Mixed (routeLabel k family fields) := by
  unfold routeLabel
  exact keyed_source k _

theorem tailEdge_source (p : Parity) (k : RouteKey) (i : Nat) :
    Mixed (tailEdge p k i) := routeLabel_source k _ _

theorem tailFork_source (p : Parity) (k : RouteKey) :
    Mixed (tailFork p k) := routeLabel_source k _ _

theorem lowerStart_source (p : Parity) (k : RouteKey) (first : Bool) :
    Mixed (lowerStart p k first) := routeLabel_source k _ _

theorem lowerEdge_source (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    Mixed (lowerEdge p k first i) := routeLabel_source k _ _

theorem westIn_source (p : Parity) (k : RouteKey) :
    Mixed (westIn p k) := routeLabel_source k _ _

theorem westEdge_source (p : Parity) (k : RouteKey) (i : Nat) :
    Mixed (westEdge p k i) := routeLabel_source k _ _

theorem westArrive_source (p : Parity) (k : RouteKey) :
    Mixed (westArrive p k) := routeLabel_source k _ _

theorem upperStart_source (p : Parity) (k : RouteKey) :
    Mixed (upperStart p k) := routeLabel_source k _ _

theorem headEdge_source (p : Parity) (k : RouteKey) (i : Nat) :
    Mixed (headEdge p k i) := routeLabel_source k _ _

/-- The LIFT_1 route launch is an LFT.2 native root and therefore uses the prefix branch. -/
theorem route_nextLaunch_stem (p : Parity) (k : RouteKey) :
    PStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
  generalize p.flip = q
  cases q <;>
    (dsimp only [paritySpell]
     simp only [← String.append_assoc, String.reduceAppend]
     ((
         repeat (first
             | (exact Tile.Construction.Family.FSide.Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FSide.Pre.intro
                                                                (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _)))))
             | apply stem_append))))

theorem shearLabel_stem (g : String) (k : Nat) :
    PStem (shearLabel g k) := by
  dsimp only [shearLabel]
  try simp only [← String.append_assoc, String.reduceAppend]
  ((
      repeat (first
          | (exact Tile.Construction.Family.FSide.Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                         exact Tile.Construction.Family.FSide.Pre.intro
                                                             (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                             (List.prefix_refl _)))))
          | apply stem_append)))

section Generic

variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by
  simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by
  simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩,
    fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String)
    (d₂ : Direction 3) (g₂ : String) (h₁ : P g₁) (h₂ : P g₂) :
    TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tileIn_setFace (t : PhysicalTile 3 String) (d : Direction 3)
    (g : Option String) (ht : TileIn P t)
    (hg : ∀ l, g = some l → P l) : TileIn P (setFace t d g) := by
  intro e l h
  simp only [setFace] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

theorem tileIn_beforeBridge (a : Move) (g : String) (up : Bool)
    (ha : TileIn P a.2) : TileIn P (beforeBridge a g up).2 :=
  tileIn_setFace _ _ _ ha (by rintro l ⟨⟩; exact hsh _ _)

theorem tileIn_afterBridge (b : Move) (g : String) (up : Bool)
    (hb : TileIn P b.2) : TileIn P (afterBridge b g up).2 :=
  tileIn_setFace _ _ _ (tileIn_setFace _ _ _ hb (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hsh _ _)

theorem allIn_shearGo (oldPrev shiftedPrev : Move) (xs : List Move)
    (hprev : TileIn P shiftedPrev.2) (hxs : AllIn P xs) :
    AllIn P (shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGo, AllIn] using hprev
  | cons cur rest ih =>
      rw [allIn_cons] at hxs
      have hnext : TileIn P (shifted cur).2 := hxs.1
      simp only [shearGo]
      split
      · rw [allIn_append, allIn_cons]
        exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev,
          allIn_bridgeMoves hsh _ _ _ _⟩,
          ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
      · split
        · rw [allIn_append, allIn_cons]
          exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev,
            allIn_bridgeMoves hsh _ _ _ _⟩,
            ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
        · rw [allIn_cons]
          exact ⟨hprev, ih _ _ hnext hxs.2⟩

theorem allIn_shearMoves (xs : List Move) (hxs : AllIn P xs) :
    AllIn P (shearMoves xs) := by
  cases xs with
  | nil => exact allIn_nil
  | cons first rest =>
      rw [allIn_cons] at hxs
      exact allIn_shearGo hsh _ _ _ hxs.1 hxs.2

end Generic

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn PStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_stem _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | exact tileIn_tile2 _ _ _ _ (northPort_stem _) (northPort_stem _)
      | (intro i _; exact tileIn_tile2 _ _ _ _ (northPort_stem _) (northPort_stem _))

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileIn PStem t) :
    TileIn PStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_stem _
  · cases h; exact northPort_stem _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn PStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_stem _) (northPort_stem _))),
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn PStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_stem _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn PStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_stem _
  · cases h; exact northPort_stem _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileIn PStem t) :
    TileIn PStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_stem _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_stem _) (northPort_stem _))), allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by ((exact tileIn_tile2 _ _ _ _ (northPort_stem _) (northPort_stem _))))

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn PStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_stem _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn PStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_stem _ _ _
  · cases h; exact northPort_stem _
  · cases h; exact resetStartSpell_stem _ _

theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

theorem tileIn_serialTile {P : String → Prop}
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String)
    (finalPort : Option (Direction 3 × String)) (i : Fin xs.length)
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

theorem allIn_serialPiece {P : String → Prop}
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String)
    (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn Mixed (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true,
    allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact stem_mixed (resetStart_stem p k)
    · exact tailEdge_source p k
    · intro d g hdg; cases hdg; exact tailFork_source p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_source p k
    · exact lowerStart_source p k true
    · exact upperStart_source p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_source p k _
      · exact lowerEdge_source p k _
      · intro d g hdg; cases hdg; exact westIn_source p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : Mixed
          (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_source p k
        · exact westEdge_source p k _
      have hout : Mixed
          (if _h : w.val + 1 < 30 then westEdge p k w.val else westArrive p k) := by
        split
        · exact westEdge_source p k _
        · exact westArrive_source p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_source p k
      · exact lowerStart_source p k false
      · exact upperStart_source p k
  · apply allIn_serialPiece
    · exact upperStart_source p k
    · exact headEdge_source p k
    · intro d g hdg; cases hdg; exact stem_mixed (route_nextLaunch_stem p k)

theorem mode_last (x : String) (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
    Tile.Construction.Family.ProbeTailOwnStrings.lastChar
        (Tile.Construction.Passes.Lift.CopyFamily.modeSpell mu x) =
      some (if mu then 'T' else 'D') := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.modeName
  rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by cases mu <;> decide)]
  cases mu <;> decide

theorem mode_mixed (x : String) (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
    Mixed (Tile.Construction.Passes.Lift.CopyFamily.modeSpell mu x) := by
  apply Tile.Construction.Family.FSide.mode_okS _
  cases mu with
  | false => exact Or.inl (by simpa using mode_last x false)
  | true => exact Or.inr (by simpa using mode_last x true)

theorem copySpell_mixed (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (l : String) :
    Mixed (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu l) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
  exact mode_mixed _ mu

theorem tileIn_copyTile (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (t : PhysicalTile 3 String) :
    TileIn Mixed (Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu t) := by
  intro e l h
  unfold Tile.Construction.Passes.Lift.CopyFamily.copyTile at h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact copySpell_mixed j mu a

theorem allIn_copyMap (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (xs : List Move) :
    AllIn Mixed (xs.map fun (q, t) => (q, Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu
                                        t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ _
  exact tileIn_copyTile j mu t

theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move)
    (launch : String) (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
      rw [allIn_cons] at hxs
      cases rest with
      | nil =>
          simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
          exact allIn_cons.mpr
            ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
      | cons b tail =>
          simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
          exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

/-- The restored LFT.3 launch is a native TRV north17 label. Only this one launch uses the prefix
branch; no TRV family traversal is assumed. -/
theorem trvLaunch_stem (p : Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) :
    PStem (Tile.Construction.Travel.TrvRoute.trvLaunch p mu) := by
  obtain ⟨r, hr⟩ :=
    Tile.Construction.Family.ApexSeamF0GuideFree.trv_stateName_head
      (Tile.Construction.Travel.TrvControl.initial mu)
  cases p <;>
    (dsimp only [Tile.Construction.Travel.TrvRoute.trvLaunch,
      Tile.Construction.Travel.TrvSpelling.northPortSpell,
          Tile.Construction.Travel.TrvSpelling.northBase,
      Tile.Construction.Travel.TrvSpelling.sourceStateName,
          Tile.Construction.Travel.TrvSpelling.paritySpell]
     simp only [hr, ← String.append_assoc, String.reduceAppend]
     ((
         repeat (first
             | (exact Tile.Construction.Family.FSide.Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FSide.Pre.intro
                                                                (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _)))))
             | apply stem_append))))

theorem copy_nextLaunch_mixed (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
        Mixed (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · exact mode_mixed _ mu
  · exact Or.inl (trvLaunch_stem p.flip (if mu then .T else .D))

theorem allIn_copyOrderedPass (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllIn Mixed (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits) := by
  simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn Mixed (Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece p j mu b) :=
      allIn_copyMap j mu _
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _)
      (copy_nextLaunch_mixed p j mu)

/-- **LIFT source exclusion for the P5 WorldShape bridge.** Every present face of the actual
R5 LFT source family meets the exact combined PROBE/reset/CHAIN source grammar.
Native keyed route faces and copied faces use the mixed nonclosed branch; the
LFT1 station and restored TRV launch use separated literal prefixes. -/
theorem lft_source_exclusion :
    Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn
      (fun _ s => Tile.Construction.Family.FSide.OK s) := by
  rintro ((⟨⟨p, s, b⟩, i⟩ | ⟨⟨p, k, n0⟩, i⟩) |
      ⟨⟨p, j, mu, n0, u, v⟩, i⟩) e l h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      shearedStationFamily] at h
    exact Or.inl (allIn_shearMoves shearLabel_stem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h)
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      Sum.elim_inr, shearedRouteFamily] at h
    exact allIn_shearMoves
      (fun g k => stem_mixed (shearLabel_stem g k)) _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.union, Sum.elim_inr,
      Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact allIn_shearMoves
      (fun g k => show Mixed (shearLabel g k) from stem_mixed (shearLabel_stem g k)) _
      (allIn_copyOrderedPass p j mu _) _ (List.getElem_mem i.isLt) e l h

end Tile.Construction.Family.FSideLft



end

-- source: Tile.Construction.Family.FSideDly
section

set_option autoImplicit false

namespace Tile.Construction.Family.FSide

namespace FDly

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

/-- A spelling ending in the DELAY mode letter is `OK`. -/
theorem mode_ok (x : String) (μ : Mode) :
    OK (x ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  apply mode_okS
  cases μ
  · exact Or.inl (by
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)
  · exact Or.inr (by
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)

theorem gateBase_stem (μ : Mode) (p : Parity) : Stem
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;>
    (unfold Tile.Construction.Family.F0DelayTagged.gateBase
     simp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
       String.reduceAppend]
     repeat (first
       | exact Stem.lit (by (open Tile.Construction.Family.OwnedCore in (
                                exact Tile.Construction.Family.FSide.Pre.intro
                                    (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                    (List.prefix_refl _))))
       | apply Stem.append))

/-- **Every tagged DELAY label is `OK`.** -/
theorem tagged_ok (a : Label) : OK (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port => exact mode_ok _ μ
  | guide μ p next port =>
      cases port <;> exact mode_ok _ μ
  | excursion μ p k port =>
      exact (show Stem "UNUSED-EXCURSION-LABEL" from Stem.lit (by (open Tile.Construction.Family.OwnedCore in (
                                                                      exact Tile.Construction.Family.FSide.Pre.intro
                                                                          (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                          (List.prefix_refl _))))).ok
  | resetStart μ p token => exact mode_ok _ μ
  | west g => exact mode_ok _ g.mode
  | route μ p k port => exact mode_ok _ μ
  | gate μ p => exact (gateBase_stem μ p).ok

end FDly

/-- **DELAY source exclusion.** Every tagged face label of the operational DELAY family meets
the combined PROBE/reset/CHAIN source grammar `SourceOK heads`. -/
theorem dly_source_exclusion :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
      (fun _ a => OK
        (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => FDly.tagged_ok a

end Tile.Construction.Family.FSide



end

-- source: Tile.Construction.Family.FSideTdn
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FSide

namespace FTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : OK g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : OK g₁) (h₂ : OK g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : OK g₁) (h₂ : OK g₂) (h₃ : OK g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : OK incoming) (hedge : ∀ n, OK (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → OK g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

theorem passName_root (j : Pass) : ∃ r, passName j = "T" ++ r :=
  ⟨"DN." ++ toString (j.val + 1), by
    unfold passName
    rw [← String.append_assoc, show ("T" ++ "DN." : String) = "TDN." by decide]⟩

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : Stem (lo j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [Tile.Construction.Passes.Tdn.Core.lo, northBase, stateName]; ((
                                                                                            (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                                                                                Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                                                                                String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                                repeat (first
                                                                                                                    | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                             exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                 (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                 (List.prefix_refl _))))
                                                                                                                    | with_reducible apply Stem.append)))))))

theorem shear_stem (crossed : String) (k : Nat) : Stem (shearSpelling crossed k) := by
  unfold shearSpelling; ((
                            ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                                String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                 repeat (first
                                                     | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                    exact Tile.Construction.Family.FSide.Pre.intro
                                                                        (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                        (List.prefix_refl _))))
                                                     | with_reducible apply Stem.append))))))

theorem guideIn_stem (j : Pass) (p : Parity) : Stem (guideIn j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideIn]; ((
                                         (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                             Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                             repeat (first
                                                                 | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                          exact Tile.Construction.Family.FSide.Pre.intro
                                                                                              (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                              (List.prefix_refl _))))
                                                                 | with_reducible apply Stem.append)))))))

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : Stem (guideEdge j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideEdge]; ((
                                           (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                               Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                               repeat (first
                                                                   | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                            exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                (List.prefix_refl _))))
                                                                   | with_reducible apply Stem.append)))))))

theorem guideFork_stem (j : Pass) (p : Parity) : Stem (guideFork j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideFork]; ((
                                           (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                               Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                               repeat (first
                                                                   | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                            exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                (List.prefix_refl _))))
                                                                   | with_reducible apply Stem.append)))))))

/-- The key is `TDN<n>`, or `Q6SER-land` on pass twelve. -/
theorem keyName_root (j : Pass) : (∃ r, keyName j = "T" ++ r) ∨ keyName j = "Q6SER-land" := by
  unfold keyName
  split
  · exact Or.inl ⟨"DN" ++ toString (j.val + 1), by
      rw [← String.append_assoc, show ("T" ++ "DN" : String) = "TDN" by decide]⟩
  · exact Or.inr rfl

/-- The reset start at either parity: the key root `T`, or the literal `Q6SER-land`. -/
theorem resetStart_stem (j : Pass) (p : Parity) : Stem (resetStart j p) := by
  rcases keyName_root j with ⟨t, ht⟩ | ht <;>
    cases p <;> (dsimp only [resetStart]; ((
                                              (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                                  Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                                  String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                  repeat (first
                                                                      | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                               exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                   (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                   (List.prefix_refl _))))
                                                                      | with_reducible apply Stem.append)))))))

/-- The gate launch after a pass, or the Q6SER HEAD launch on pass twelve. -/
theorem nextLaunch_stem (j : Pass) (p : Parity) : Stem (nextLaunch j p) := by
  unfold nextLaunch
  split
  · exact lo_stem _ _ _
  · cases p <;>
      (dsimp only [q6serLaunch, northBase]
       simp only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, Bool.not_true,
         Bool.not_false, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
       ((
           repeat (first
               | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                              exact Tile.Construction.Family.FSide.Pre.intro
                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                  (List.prefix_refl _))))
               | with_reducible apply Stem.append))))

/-- A TDN station label: `north17[base,<family>[<p>,<p>:kTDN.…` at either parity `p`. -/
theorem baseLab_stem (family : String) (j : Pass) (p : Parity) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.baseLab family
        (parityName p :: stateName j p :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head2 (parityName p) (stateName j p) fields
  obtain ⟨t, ht⟩ := passName_root j
  unfold Tile.Construction.Passes.Tdn.Station.baseLab northBase
      Tile.Construction.Passes.Tdn.Station.rawLab
  rw [hr]
  cases p
  · have h := (Stem.lit he).append (t ++ r ++ "]" ++ "]]")
    have e : ("[e,e:kT" : String) = "[" ++ ("e" ++ ("," ++ ("e" ++ (":k" ++ "T")))) := by decide
    simpa only [Tile.Construction.Passes.Tdn.Core.parityName,
        Tile.Construction.Passes.Tdn.Core.stateName, ht,
      Bool.false_eq_true, ↓reduceIte, e, String.append_assoc] using h
  · have h := (Stem.lit ho).append (t ++ r ++ "]" ++ "]]")
    have e : ("[o,o:kT" : String) = "[" ++ ("o" ++ ("," ++ ("o" ++ (":k" ++ "T")))) := by decide
    simpa only [Tile.Construction.Passes.Tdn.Core.parityName,
        Tile.Construction.Passes.Tdn.Core.stateName, ht, ↓reduceIte, e,
      String.append_assoc] using h

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) :=
  baseLab_stem family j p fields he ho

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) :=
  baseLab_stem family j p _ he ho

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.sa j p b) :=
  localLab_stem _ _ _ _ (by (open Tile.Construction.Family.OwnedCore in (
                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                 exact Tile.Construction.Family.FSide.Pre.intro
                                                                     (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                     (List.prefix_refl _))))))) (by (open Tile.Construction.Family.OwnedCore in (
                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                  exact Tile.Construction.Family.FSide.Pre.intro
                                                                                      (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                      (List.prefix_refl _)))))))

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  obtain ⟨t, ht⟩ := passName_root j
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdn.Station.transitionFields, String.intercalate_cons_cons,
      String.intercalate_singleton, Tile.Construction.Passes.Tdn.Core.stateName]
     ((
         (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
             Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                             repeat (first
                                 | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                          exact Tile.Construction.Family.FSide.Pre.intro
                                                              (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                              (List.prefix_refl _))))
                                 | with_reducible apply Stem.append)))))))

/-- The literal key suffix `#TDN<n>` / `#Q6SER-land`: last character not `]`, second-to-last
not `F`. -/
theorem keySuffix_facts (j : Pass) :
    2 ≤ ("#" ++ keyName j).toList.length ∧
      Tile.Construction.Family.ProbeTailOwnStrings.penult ("#" ++ keyName j) ≠ some 'F' ∧
      Tile.Construction.Family.ProbeTailOwnStrings.penult ("#" ++ keyName j) ≠ some 'e' := by
  fin_cases j <;> decide

/-- **A keyed route label is `OK`** on the unframed nonclosed branch of its key suffix,
whatever its (possibly reset-head) prefix and fields. -/
theorem keyed_ok (j : Pass) (base : String) : OK (Tile.Construction.Passes.Tdn.Route.keyed j
    base) := by
  obtain ⟨h1, h2, h3⟩ := keySuffix_facts j
  unfold Tile.Construction.Passes.Tdn.Route.keyed
  rw [String.append_assoc]
  exact suffix_okS base _ h1 h2 h3

theorem routeLabel_ok (j : Pass) (family : String) (fields : List String) :
    OK (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel
  exact keyed_ok j _

theorem tailEdge_ok (j : Pass) (p : Parity) (i : Nat) :
    OK (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) := routeLabel_ok _ _ _

theorem tailFork_ok (j : Pass) (p : Parity) :
    OK (Tile.Construction.Passes.Tdn.Route.tailFork j p) := routeLabel_ok _ _ _

theorem lowerStart_ok (j : Pass) (p : Parity) (f : Bool) :
    OK (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) := routeLabel_ok _ _ _

theorem lowerEdge_ok (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    OK (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) := routeLabel_ok _ _ _

theorem westIn_ok (j : Pass) (p : Parity) :
    OK (Tile.Construction.Passes.Tdn.Route.westIn j p) := routeLabel_ok _ _ _

theorem westEdge_ok (j : Pass) (p : Parity) (i : Nat) :
    OK (Tile.Construction.Passes.Tdn.Route.westEdge j p i) := routeLabel_ok _ _ _

theorem westArrive_ok (j : Pass) (p : Parity) :
    OK (Tile.Construction.Passes.Tdn.Route.westArrive j p) := routeLabel_ok _ _ _

theorem upperStart_ok (j : Pass) (p : Parity) :
    OK (Tile.Construction.Passes.Tdn.Route.upperStart j p) := routeLabel_ok _ _ _

theorem headEdge_ok (j : Pass) (p : Parity) (i : Nat) :
    OK (Tile.Construction.Passes.Tdn.Route.headEdge j p i) := routeLabel_ok _ _ _

open Tile.Construction.Passes.Tdn.Station in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;>
    ((
        repeat (with_reducible first
            | apply tile2_TS
            | apply tile3_TS
            | apply ite_TS
            | apply withFace_TS
            | exact OS_none
            | apply OS_some
            | exact (lo_stem _ _ _).ok
            | exact (shear_stem _ _).ok
            | exact (guideIn_stem _ _).ok
            | exact (guideEdge_stem _ _ _).ok
            | exact (guideFork_stem _ _).ok
            | exact (resetStart_stem _ _).ok
            | exact (nextLaunch_stem _ _).ok
            | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                             exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                 (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                 (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                      exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                          (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                          (List.prefix_refl _)))))))).ok
            | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                    exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                        (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                        (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                             exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                 (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                 (List.prefix_refl _)))))))).ok
            | exact (sa_stem _ _ _).ok
            | exact (bridgeLab_stem _ _ _ _ _).ok
            | exact tailEdge_ok _ _ _
            | exact tailFork_ok _ _
            | exact lowerStart_ok _ _ _
            | exact lowerEdge_ok _ _ _ _
            | exact westIn_ok _ _
            | exact westEdge_ok _ _ _
            | exact westArrive_ok _ _
            | exact upperStart_ok _ _
            | exact headEdge_ok _ _ _
            | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> ((
                               repeat (with_reducible first
                                   | apply tile2_TS
                                   | apply tile3_TS
                                   | apply ite_TS
                                   | apply withFace_TS
                                   | exact OS_none
                                   | apply OS_some
                                   | exact (lo_stem _ _ _).ok
                                   | exact (shear_stem _ _).ok
                                   | exact (guideIn_stem _ _).ok
                                   | exact (guideEdge_stem _ _ _).ok
                                   | exact (guideFork_stem _ _).ok
                                   | exact (resetStart_stem _ _).ok
                                   | exact (nextLaunch_stem _ _).ok
                                   | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                    exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                        (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                        (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                             exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                 (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                 (List.prefix_refl _)))))))).ok
                                   | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                           exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                               (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                               (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                    exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                        (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                        (List.prefix_refl _)))))))).ok
                                   | exact (sa_stem _ _ _).ok
                                   | exact (bridgeLab_stem _ _ _ _ _).ok
                                   | exact tailEdge_ok _ _ _
                                   | exact tailFork_ok _ _
                                   | exact lowerStart_ok _ _ _
                                   | exact lowerEdge_ok _ _ _ _
                                   | exact westIn_ok _ _
                                   | exact westEdge_ok _ _ _
                                   | exact westArrive_ok _ _
                                   | exact upperStart_ok _ _
                                   | exact headEdge_ok _ _ _
                                   | assumption)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                    repeat (with_reducible first
                                                                        | apply tile2_TS
                                                                        | apply tile3_TS
                                                                        | apply ite_TS
                                                                        | apply withFace_TS
                                                                        | exact OS_none
                                                                        | apply OS_some
                                                                        | exact (lo_stem _ _ _).ok
                                                                        | exact (shear_stem _ _).ok
                                                                        | exact (guideIn_stem _ _).ok
                                                                        | exact (guideEdge_stem _ _ _).ok
                                                                        | exact (guideFork_stem _ _).ok
                                                                        | exact (resetStart_stem _ _).ok
                                                                        | exact (nextLaunch_stem _ _).ok
                                                                        | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                         exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                             (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                             (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                      (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                      (List.prefix_refl _)))))))).ok
                                                                        | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                    (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                    (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                             (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                             (List.prefix_refl _)))))))).ok
                                                                        | exact (sa_stem _ _ _).ok
                                                                        | exact (bridgeLab_stem _ _ _ _ _).ok
                                                                        | exact tailEdge_ok _ _ _
                                                                        | exact tailFork_ok _ _
                                                                        | exact lowerStart_ok _ _ _
                                                                        | exact lowerEdge_ok _ _ _ _
                                                                        | exact westIn_ok _ _
                                                                        | exact westEdge_ok _ _ _
                                                                        | exact westArrive_ok _ _
                                                                        | exact upperStart_ok _ _
                                                                        | exact headEdge_ok _ _ _
                                                                        | assumption)))
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    ((
        repeat (with_reducible first
            | apply tile2_TS
            | apply tile3_TS
            | apply ite_TS
            | apply withFace_TS
            | exact OS_none
            | apply OS_some
            | exact (lo_stem _ _ _).ok
            | exact (shear_stem _ _).ok
            | exact (guideIn_stem _ _).ok
            | exact (guideEdge_stem _ _ _).ok
            | exact (guideFork_stem _ _).ok
            | exact (resetStart_stem _ _).ok
            | exact (nextLaunch_stem _ _).ok
            | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                             exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                 (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                 (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                      exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                          (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                          (List.prefix_refl _)))))))).ok
            | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                    exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                        (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                        (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                             exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                 (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                 (List.prefix_refl _)))))))).ok
            | exact (sa_stem _ _ _).ok
            | exact (bridgeLab_stem _ _ _ _ _).ok
            | exact tailEdge_ok _ _ _
            | exact tailFork_ok _ _
            | exact lowerStart_ok _ _ _
            | exact lowerEdge_ok _ _ _ _
            | exact westIn_ok _ _
            | exact westEdge_ok _ _ _
            | exact westArrive_ok _ _
            | exact upperStart_ok _ _
            | exact headEdge_ok _ _ _
            | assumption)))
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                     repeat (with_reducible first
                                                                                         | apply tile2_TS
                                                                                         | apply tile3_TS
                                                                                         | apply ite_TS
                                                                                         | apply withFace_TS
                                                                                         | exact OS_none
                                                                                         | apply OS_some
                                                                                         | exact (lo_stem _ _ _).ok
                                                                                         | exact (shear_stem _ _).ok
                                                                                         | exact (guideIn_stem _ _).ok
                                                                                         | exact (guideEdge_stem _ _ _).ok
                                                                                         | exact (guideFork_stem _ _).ok
                                                                                         | exact (resetStart_stem _ _).ok
                                                                                         | exact (nextLaunch_stem _ _).ok
                                                                                         | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                          exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                              (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                              (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       (List.prefix_refl _)))))))).ok
                                                                                         | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                 exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                     (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                     (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              (List.prefix_refl _)))))))).ok
                                                                                         | exact (sa_stem _ _ _).ok
                                                                                         | exact (bridgeLab_stem _ _ _ _ _).ok
                                                                                         | exact tailEdge_ok _ _ _
                                                                                         | exact tailFork_ok _ _
                                                                                         | exact lowerStart_ok _ _ _
                                                                                         | exact lowerEdge_ok _ _ _ _
                                                                                         | exact westIn_ok _ _
                                                                                         | exact westEdge_ok _ _ _
                                                                                         | exact westArrive_ok _ _
                                                                                         | exact upperStart_ok _ _
                                                                                         | exact headEdge_ok _ _ _
                                                                                         | assumption)))
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;>
        ((
            repeat (with_reducible first
                | apply tile2_TS
                | apply tile3_TS
                | apply ite_TS
                | apply withFace_TS
                | exact OS_none
                | apply OS_some
                | exact (lo_stem _ _ _).ok
                | exact (shear_stem _ _).ok
                | exact (guideIn_stem _ _).ok
                | exact (guideEdge_stem _ _ _).ok
                | exact (guideFork_stem _ _).ok
                | exact (resetStart_stem _ _).ok
                | exact (nextLaunch_stem _ _).ok
                | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                 exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                     (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                     (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                          exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                              (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                              (List.prefix_refl _)))))))).ok
                | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                        exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                            (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                            (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                 exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                     (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                     (List.prefix_refl _)))))))).ok
                | exact (sa_stem _ _ _).ok
                | exact (bridgeLab_stem _ _ _ _ _).ok
                | exact tailEdge_ok _ _ _
                | exact tailFork_ok _ _
                | exact lowerStart_ok _ _ _
                | exact lowerEdge_ok _ _ _ _
                | exact westIn_ok _ _
                | exact westEdge_ok _ _ _
                | exact westArrive_ok _ _
                | exact upperStart_ok _ _
                | exact headEdge_ok _ _ _
                | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact (transitionLab_stem _ _ _ _ _ (by (open Tile.Construction.Family.OwnedCore in (
                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                 exact Tile.Construction.Family.FSide.Pre.intro
                                                                                     (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                     (List.prefix_refl _))))))) (by (open Tile.Construction.Family.OwnedCore in (
                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                  exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                      (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                      (List.prefix_refl _)))))))).ok
  · split
    · exact (transitionLab_stem _ _ _ _ _ (by (open Tile.Construction.Family.OwnedCore in (
                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                   exact Tile.Construction.Family.FSide.Pre.intro
                                                                                       (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                       (List.prefix_refl _))))))) (by (open Tile.Construction.Family.OwnedCore in (
                                                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                    exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                        (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                        (List.prefix_refl _)))))))).ok
    · exact (lo_stem _ _ _).ok

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                      repeat (with_reducible first
                                                                          | apply tile2_TS
                                                                          | apply tile3_TS
                                                                          | apply ite_TS
                                                                          | apply withFace_TS
                                                                          | exact OS_none
                                                                          | apply OS_some
                                                                          | exact (lo_stem _ _ _).ok
                                                                          | exact (shear_stem _ _).ok
                                                                          | exact (guideIn_stem _ _).ok
                                                                          | exact (guideEdge_stem _ _ _).ok
                                                                          | exact (guideFork_stem _ _).ok
                                                                          | exact (resetStart_stem _ _).ok
                                                                          | exact (nextLaunch_stem _ _).ok
                                                                          | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                           exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                               (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                               (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                        (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                        (List.prefix_refl _)))))))).ok
                                                                          | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                  exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                      (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                      (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                               (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                               (List.prefix_refl _)))))))).ok
                                                                          | exact (sa_stem _ _ _).ok
                                                                          | exact (bridgeLab_stem _ _ _ _ _).ok
                                                                          | exact tailEdge_ok _ _ _
                                                                          | exact tailFork_ok _ _
                                                                          | exact lowerStart_ok _ _ _
                                                                          | exact lowerEdge_ok _ _ _ _
                                                                          | exact westIn_ok _ _
                                                                          | exact westEdge_ok _ _ _
                                                                          | exact westArrive_ok _ _
                                                                          | exact upperStart_ok _ _
                                                                          | exact headEdge_ok _ _ _
                                                                          | assumption)))
  · subst hm; (try dsimp only); ((
                                    repeat (with_reducible first
                                        | apply tile2_TS
                                        | apply tile3_TS
                                        | apply ite_TS
                                        | apply withFace_TS
                                        | exact OS_none
                                        | apply OS_some
                                        | exact (lo_stem _ _ _).ok
                                        | exact (shear_stem _ _).ok
                                        | exact (guideIn_stem _ _).ok
                                        | exact (guideEdge_stem _ _ _).ok
                                        | exact (guideFork_stem _ _).ok
                                        | exact (resetStart_stem _ _).ok
                                        | exact (nextLaunch_stem _ _).ok
                                        | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                         exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                             (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                             (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                  exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                      (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                      (List.prefix_refl _)))))))).ok
                                        | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                    (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                    (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                         exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                             (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                             (List.prefix_refl _)))))))).ok
                                        | exact (sa_stem _ _ _).ok
                                        | exact (bridgeLab_stem _ _ _ _ _).ok
                                        | exact tailEdge_ok _ _ _
                                        | exact tailFork_ok _ _
                                        | exact lowerStart_ok _ _ _
                                        | exact lowerEdge_ok _ _ _ _
                                        | exact westIn_ok _ _
                                        | exact westEdge_ok _ _ _
                                        | exact westArrive_ok _ _
                                        | exact upperStart_ok _ _
                                        | exact headEdge_ok _ _ _
                                        | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact (lo_stem _ _ _).ok
          | exact (shear_stem _ _).ok
          | exact (guideIn_stem _ _).ok
          | exact (guideEdge_stem _ _ _).ok
          | exact (guideFork_stem _ _).ok
          | exact (resetStart_stem _ _).ok
          | exact (nextLaunch_stem _ _).ok
          | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                           exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                               (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                               (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                    exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                        (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                        (List.prefix_refl _)))))))).ok
          | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                  exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                      (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                      (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                           exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                               (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                               (List.prefix_refl _)))))))).ok
          | exact (sa_stem _ _ _).ok
          | exact (bridgeLab_stem _ _ _ _ _).ok
          | exact tailEdge_ok _ _ _
          | exact tailFork_ok _ _
          | exact lowerStart_ok _ _ _
          | exact lowerEdge_ok _ _ _ _
          | exact westIn_ok _ _
          | exact westEdge_ok _ _ _
          | exact westArrive_ok _ _
          | exact upperStart_ok _ _
          | exact headEdge_ok _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact (lo_stem _ _ _).ok
                                      | exact (shear_stem _ _).ok
                                      | exact (guideIn_stem _ _).ok
                                      | exact (guideEdge_stem _ _ _).ok
                                      | exact (guideFork_stem _ _).ok
                                      | exact (resetStart_stem _ _).ok
                                      | exact (nextLaunch_stem _ _).ok
                                      | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                       exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                           (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                           (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                    (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                    (List.prefix_refl _)))))))).ok
                                      | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                  (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                       exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                           (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                           (List.prefix_refl _)))))))).ok
                                      | exact (sa_stem _ _ _).ok
                                      | exact (bridgeLab_stem _ _ _ _ _).ok
                                      | exact tailEdge_ok _ _ _
                                      | exact tailFork_ok _ _
                                      | exact lowerStart_ok _ _ _
                                      | exact lowerEdge_ok _ _ _ _
                                      | exact westIn_ok _ _
                                      | exact westEdge_ok _ _ _
                                      | exact westArrive_ok _ _
                                      | exact upperStart_ok _ _
                                      | exact headEdge_ok _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact (lo_stem _ _ _).ok
                                      | exact (shear_stem _ _).ok
                                      | exact (guideIn_stem _ _).ok
                                      | exact (guideEdge_stem _ _ _).ok
                                      | exact (guideFork_stem _ _).ok
                                      | exact (resetStart_stem _ _).ok
                                      | exact (nextLaunch_stem _ _).ok
                                      | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                       exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                           (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                           (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                    (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                    (List.prefix_refl _)))))))).ok
                                      | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                  (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                       exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                           (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                           (List.prefix_refl _)))))))).ok
                                      | exact (sa_stem _ _ _).ok
                                      | exact (bridgeLab_stem _ _ _ _ _).ok
                                      | exact tailEdge_ok _ _ _
                                      | exact tailFork_ok _ _
                                      | exact lowerStart_ok _ _ _
                                      | exact lowerEdge_ok _ _ _ _
                                      | exact westIn_ok _ _
                                      | exact westEdge_ok _ _ _
                                      | exact westArrive_ok _ _
                                      | exact upperStart_ok _ _
                                      | exact headEdge_ok _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; ((
                                repeat (with_reducible first
                                    | apply tile2_TS
                                    | apply tile3_TS
                                    | apply ite_TS
                                    | apply withFace_TS
                                    | exact OS_none
                                    | apply OS_some
                                    | exact (lo_stem _ _ _).ok
                                    | exact (shear_stem _ _).ok
                                    | exact (guideIn_stem _ _).ok
                                    | exact (guideEdge_stem _ _ _).ok
                                    | exact (guideFork_stem _ _).ok
                                    | exact (resetStart_stem _ _).ok
                                    | exact (nextLaunch_stem _ _).ok
                                    | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                     exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                         (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                         (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                  (List.prefix_refl _)))))))).ok
                                    | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                            exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                     exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                         (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                         (List.prefix_refl _)))))))).ok
                                    | exact (sa_stem _ _ _).ok
                                    | exact (bridgeLab_stem _ _ _ _ _).ok
                                    | exact tailEdge_ok _ _ _
                                    | exact tailFork_ok _ _
                                    | exact lowerStart_ok _ _ _
                                    | exact lowerEdge_ok _ _ _ _
                                    | exact westIn_ok _ _
                                    | exact westEdge_ok _ _ _
                                    | exact westArrive_ok _ _
                                    | exact upperStart_ok _ _
                                    | exact headEdge_ok _ _ _
                                    | assumption))))

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact (lo_stem _ _ _).ok
          | exact (shear_stem _ _).ok
          | exact (guideIn_stem _ _).ok
          | exact (guideEdge_stem _ _ _).ok
          | exact (guideFork_stem _ _).ok
          | exact (resetStart_stem _ _).ok
          | exact (nextLaunch_stem _ _).ok
          | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                           exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                               (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                               (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                    exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                        (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                        (List.prefix_refl _)))))))).ok
          | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                  exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                      (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                      (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                           exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                               (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                               (List.prefix_refl _)))))))).ok
          | exact (sa_stem _ _ _).ok
          | exact (bridgeLab_stem _ _ _ _ _).ok
          | exact tailEdge_ok _ _ _
          | exact tailFork_ok _ _
          | exact lowerStart_ok _ _ _
          | exact lowerEdge_ok _ _ _ _
          | exact westIn_ok _ _
          | exact westEdge_ok _ _ _
          | exact westArrive_ok _ _
          | exact upperStart_ok _ _
          | exact headEdge_ok _ _ _
          | assumption)))

theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;> split <;> simp only
                          [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact (lo_stem _ _ _).ok
                                                                                             | exact (shear_stem _ _).ok
                                                                                             | exact (guideIn_stem _ _).ok
                                                                                             | exact (guideEdge_stem _ _ _).ok
                                                                                             | exact (guideFork_stem _ _).ok
                                                                                             | exact (resetStart_stem _ _).ok
                                                                                             | exact (nextLaunch_stem _ _).ok
                                                                                             | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                  (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           (List.prefix_refl _)))))))).ok
                                                                                             | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                     exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                         (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                         (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  (List.prefix_refl _)))))))).ok
                                                                                             | exact (sa_stem _ _ _).ok
                                                                                             | exact (bridgeLab_stem _ _ _ _ _).ok
                                                                                             | exact tailEdge_ok _ _ _
                                                                                             | exact tailFork_ok _ _
                                                                                             | exact lowerStart_ok _ _ _
                                                                                             | exact lowerEdge_ok _ _ _ _
                                                                                             | exact westIn_ok _ _
                                                                                             | exact westEdge_ok _ _ _
                                                                                             | exact westArrive_ok _ _
                                                                                             | exact upperStart_ok _ _
                                                                                             | exact headEdge_ok _ _ _
                                                                                             | assumption)))

theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> simp only [Tile.Construction.Passes.Tdn.GuideFork.guideRelabel] <;> ((
                                                                                          repeat (with_reducible first
                                                                                              | apply tile2_TS
                                                                                              | apply tile3_TS
                                                                                              | apply ite_TS
                                                                                              | apply withFace_TS
                                                                                              | exact OS_none
                                                                                              | apply OS_some
                                                                                              | exact (lo_stem _ _ _).ok
                                                                                              | exact (shear_stem _ _).ok
                                                                                              | exact (guideIn_stem _ _).ok
                                                                                              | exact (guideEdge_stem _ _ _).ok
                                                                                              | exact (guideFork_stem _ _).ok
                                                                                              | exact (resetStart_stem _ _).ok
                                                                                              | exact (nextLaunch_stem _ _).ok
                                                                                              | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                               exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                   (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                   (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            (List.prefix_refl _)))))))).ok
                                                                                              | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                      exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                          (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                          (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   (List.prefix_refl _)))))))).ok
                                                                                              | exact (sa_stem _ _ _).ok
                                                                                              | exact (bridgeLab_stem _ _ _ _ _).ok
                                                                                              | exact tailEdge_ok _ _ _
                                                                                              | exact tailFork_ok _ _
                                                                                              | exact lowerStart_ok _ _ _
                                                                                              | exact lowerEdge_ok _ _ _ _
                                                                                              | exact westIn_ok _ _
                                                                                              | exact westEdge_ok _ _ _
                                                                                              | exact westArrive_ok _ _
                                                                                              | exact upperStart_ok _ _
                                                                                              | exact headEdge_ok _ _ _
                                                                                              | assumption)))

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact (lo_stem _ _ _).ok
          | exact (shear_stem _ _).ok
          | exact (guideIn_stem _ _).ok
          | exact (guideEdge_stem _ _ _).ok
          | exact (guideFork_stem _ _).ok
          | exact (resetStart_stem _ _).ok
          | exact (nextLaunch_stem _ _).ok
          | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                           exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                               (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                               (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                    exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                        (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                        (List.prefix_refl _)))))))).ok
          | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                  exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                      (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                      (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                           exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                               (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                               (List.prefix_refl _)))))))).ok
          | exact (sa_stem _ _ _).ok
          | exact (bridgeLab_stem _ _ _ _ _).ok
          | exact tailEdge_ok _ _ _
          | exact tailFork_ok _ _
          | exact lowerStart_ok _ _ _
          | exact lowerEdge_ok _ _ _ _
          | exact westIn_ok _ _
          | exact westEdge_ok _ _ _
          | exact westArrive_ok _ _
          | exact upperStart_ok _ _
          | exact headEdge_ok _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _).ok (tailEdge_ok _ _)
        (fun d g h => by cases h; exact tailFork_ok _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact (lo_stem _ _ _).ok
                                             | exact (shear_stem _ _).ok
                                             | exact (guideIn_stem _ _).ok
                                             | exact (guideEdge_stem _ _ _).ok
                                             | exact (guideFork_stem _ _).ok
                                             | exact (resetStart_stem _ _).ok
                                             | exact (nextLaunch_stem _ _).ok
                                             | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                  (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                       exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                           (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                           (List.prefix_refl _)))))))).ok
                                             | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                     exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                         (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                         (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                  (List.prefix_refl _)))))))).ok
                                             | exact (sa_stem _ _ _).ok
                                             | exact (bridgeLab_stem _ _ _ _ _).ok
                                             | exact tailEdge_ok _ _ _
                                             | exact tailFork_ok _ _
                                             | exact lowerStart_ok _ _ _
                                             | exact lowerEdge_ok _ _ _ _
                                             | exact westIn_ok _ _
                                             | exact westEdge_ok _ _ _
                                             | exact westArrive_ok _ _
                                             | exact upperStart_ok _ _
                                             | exact headEdge_ok _ _ _
                                             | assumption)))
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_ok _ _ _) (lowerEdge_ok _ _ _)
        (fun d g h => by cases h; exact westIn_ok _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_ok _ _ _) (lowerEdge_ok _ _ _)
        (fun d g h => by cases h; exact westIn_ok _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact (lo_stem _ _ _).ok
                                             | exact (shear_stem _ _).ok
                                             | exact (guideIn_stem _ _).ok
                                             | exact (guideEdge_stem _ _ _).ok
                                             | exact (guideFork_stem _ _).ok
                                             | exact (resetStart_stem _ _).ok
                                             | exact (nextLaunch_stem _ _).ok
                                             | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                  (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                       exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                           (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                           (List.prefix_refl _)))))))).ok
                                             | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                     exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                         (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                         (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                  (List.prefix_refl _)))))))).ok
                                             | exact (sa_stem _ _ _).ok
                                             | exact (bridgeLab_stem _ _ _ _ _).ok
                                             | exact tailEdge_ok _ _ _
                                             | exact tailFork_ok _ _
                                             | exact lowerStart_ok _ _ _
                                             | exact lowerEdge_ok _ _ _ _
                                             | exact westIn_ok _ _
                                             | exact westEdge_ok _ _ _
                                             | exact westArrive_ok _ _
                                             | exact upperStart_ok _ _
                                             | exact headEdge_ok _ _ _
                                             | assumption)))
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact (lo_stem _ _ _).ok
                                             | exact (shear_stem _ _).ok
                                             | exact (guideIn_stem _ _).ok
                                             | exact (guideEdge_stem _ _ _).ok
                                             | exact (guideFork_stem _ _).ok
                                             | exact (resetStart_stem _ _).ok
                                             | exact (nextLaunch_stem _ _).ok
                                             | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                  (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                       exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                           (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                           (List.prefix_refl _)))))))).ok
                                             | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                     exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                         (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                         (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                  (List.prefix_refl _)))))))).ok
                                             | exact (sa_stem _ _ _).ok
                                             | exact (bridgeLab_stem _ _ _ _ _).ok
                                             | exact tailEdge_ok _ _ _
                                             | exact tailFork_ok _ _
                                             | exact lowerStart_ok _ _ _
                                             | exact lowerEdge_ok _ _ _ _
                                             | exact westIn_ok _ _
                                             | exact westEdge_ok _ _ _
                                             | exact westArrive_ok _ _
                                             | exact upperStart_ok _ _
                                             | exact headEdge_ok _ _ _
                                             | assumption)))
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_ok _ _) (headEdge_ok _ _)
        (fun d g h => by cases h; exact (nextLaunch_stem _ _).ok)

open Tile.Construction.Passes.Tdn.Route in
theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> simp only [baseTile, clearAndSet, shearLabel] <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact (shear_stem _ _).ok
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                 repeat (with_reducible first
                                                                                     | apply tile2_TS
                                                                                     | apply tile3_TS
                                                                                     | apply ite_TS
                                                                                     | apply withFace_TS
                                                                                     | exact OS_none
                                                                                     | apply OS_some
                                                                                     | exact (lo_stem _ _ _).ok
                                                                                     | exact (shear_stem _ _).ok
                                                                                     | exact (guideIn_stem _ _).ok
                                                                                     | exact (guideEdge_stem _ _ _).ok
                                                                                     | exact (guideFork_stem _ _).ok
                                                                                     | exact (resetStart_stem _ _).ok
                                                                                     | exact (nextLaunch_stem _ _).ok
                                                                                     | exact (localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                      exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                          (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                          (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   (List.prefix_refl _)))))))).ok
                                                                                     | exact (transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                             exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                 (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                 (List.prefix_refl _))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          (List.prefix_refl _)))))))).ok
                                                                                     | exact (sa_stem _ _ _).ok
                                                                                     | exact (bridgeLab_stem _ _ _ _ _).ok
                                                                                     | exact tailEdge_ok _ _ _
                                                                                     | exact tailFork_ok _ _
                                                                                     | exact lowerStart_ok _ _ _
                                                                                     | exact lowerEdge_ok _ _ _ _
                                                                                     | exact westIn_ok _ _
                                                                                     | exact westEdge_ok _ _ _
                                                                                     | exact westArrive_ok _ _
                                                                                     | exact upperStart_ok _ _
                                                                                     | exact headEdge_ok _ _ _
                                                                                     | assumption)))

theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TS t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

end FTdn

/-- **TDN source exclusion.** Every face label of every tile of the R5 F0 TDN component meets
the combined PROBE/reset/CHAIN source grammar `SourceOK heads`: a separated literal prefix, or
(keyed route labels) an unframed nonclosed key suffix. -/
theorem tdn_source_exclusion :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun _ s => OK s) := by
  intro i e l h
  exact FTdn.component_stock_TS _ (Tile.Construction.Family.Family.gen_mem_stock _ i) e l h

end Tile.Construction.Family.FSide



end

-- source: Tile.Construction.Family.FSideTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FSide

namespace FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- A TDM mode-suffixed spelling is `OK`. -/
theorem mode_ok (μ : Mode) (a : String) : OK (modeSpell μ a) := by
  apply mode_okS
  cases μ
  · exact Or.inl (by
      unfold modeSpell
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)
  · exact Or.inr (by
      unfold modeSpell
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)

theorem localLab_ok (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String) : OK (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  mode_ok _ _

theorem transitionLab_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool) (family : String)
    (fields : List String) : OK (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family
        fields) :=
  mode_ok _ _

theorem lo_ok (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    OK (Tile.Construction.Passes.Tdm.North.lo j μ p k) := mode_ok _ _

theorem sa_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    OK (Tile.Construction.Passes.Tdm.North.sa j μ p b) := mode_ok _ _

theorem bridgeLab_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : OK (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n o) :=
        mode_ok _ _

theorem shearSpelling_ok (c : String) (k : Nat) :
    OK (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  apply Stem.ok
  repeat (first
    | exact Stem.lit (by (open Tile.Construction.Family.OwnedCore in (
                             exact Tile.Construction.Family.FSide.Pre.intro
                                 (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                 (List.prefix_refl _))))
    | apply Stem.append)

theorem routeLabel_ok (j : Pass) (μ : Mode) (family : String) (fields : List String) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j μ family fields) := mode_ok _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (tailEdge j μ p i) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailFork_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (tailFork j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerStart_ok (j : Pass) (μ : Mode) (p : Parity) (f : Bool) :
    OK (lowerStart j μ p f) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerEdge_ok (j : Pass) (μ : Mode) (p : Parity) (f : Bool) (i : Nat) :
    OK (lowerEdge j μ p f i) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westIn_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (westIn j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (westEdge j μ p i) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westArrive_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (westArrive j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem upperStart_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (upperStart j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem headEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (headEdge j μ p i) := routeLabel_ok _ _ _ _

theorem resetStart_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := mode_ok _ _

theorem resetStartFork_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j μ p) := mode_ok _ _

/-- The next TDM pass launch is mode-suffixed; the final DELAY launch ends with the DELAY mode
letter. -/
theorem nextLaunch_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_ok _ _ _ _
  · exact FDly.mode_ok _ _

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : OK g₁) (h₂ : OK g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : OK g₁) (h₂ : OK g₂) (h₃ : OK g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : OK g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_ok _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, OK (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : OK incoming) (hedge : ∀ n, OK (edge n)) (hg : OK g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α →
    List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_ok _ _ _ _
                                                                                     | exact sa_ok _ _ _ _
                                                                                     | exact localLab_ok _ _ _ _ _
                                                                                     | exact transitionLab_ok _ _ _ _ _ _
                                                                                     | exact bridgeLab_ok _ _ _ _ _ _
                                                                                     | exact shearSpelling_ok _ _
                                                                                     | exact mode_ok _ _)))))))))

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_ok _ _ _ _
                                                                                       | exact sa_ok _ _ _ _
                                                                                       | exact localLab_ok _ _ _ _ _
                                                                                       | exact transitionLab_ok _ _ _ _ _ _
                                                                                       | exact bridgeLab_ok _ _ _ _ _ _
                                                                                       | exact shearSpelling_ok _ _
                                                                                       | exact mode_ok _ _)))))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ((
          repeat (with_reducible first
              | exact MovesStem.nil
              | apply MovesStem.cons
              | apply MovesStem.append
              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                     repeat (with_reducible first
                         | assumption
                         | apply ite_stem
                         | apply withFace_none_stem
                         | apply withFace_some_stem
                         | apply tile2_stem
                         | apply tile3_stem
                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                               with_reducible first
                       | exact lo_ok _ _ _ _
                       | exact sa_ok _ _ _ _
                       | exact localLab_ok _ _ _ _ _
                       | exact transitionLab_ok _ _ _ _ _ _
                       | exact bridgeLab_ok _ _ _ _ _ _
                       | exact shearSpelling_ok _ _
                       | exact mode_ok _ _)))))))))
    · dsimp only; ((
                      repeat (with_reducible first
                          | assumption
                          | apply ite_stem
                          | apply withFace_none_stem
                          | apply withFace_some_stem
                          | apply tile2_stem
                          | apply tile3_stem
                          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                with_reducible first
                        | exact lo_ok _ _ _ _
                        | exact sa_ok _ _ _ _
                        | exact localLab_ok _ _ _ _ _
                        | exact transitionLab_ok _ _ _ _ _ _
                        | exact bridgeLab_ok _ _ _ _ _ _
                        | exact shearSpelling_ok _ _
                        | exact mode_ok _ _)))))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_ok _ _ _ _
                                                                                       | exact sa_ok _ _ _ _
                                                                                       | exact localLab_ok _ _ _ _ _
                                                                                       | exact transitionLab_ok _ _ _ _ _ _
                                                                                       | exact bridgeLab_ok _ _ _ _ _ _
                                                                                       | exact shearSpelling_ok _ _
                                                                                       | exact mode_ok _ _)))))))))

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · ((
        with_reducible first
            | exact lo_ok _ _ _ _
            | exact sa_ok _ _ _ _
            | exact localLab_ok _ _ _ _ _
            | exact transitionLab_ok _ _ _ _ _ _
            | exact bridgeLab_ok _ _ _ _ _ _
            | exact shearSpelling_ok _ _
            | exact mode_ok _ _))
  · split <;> ((
                  with_reducible first
                      | exact lo_ok _ _ _ _
                      | exact sa_ok _ _ _ _
                      | exact localLab_ok _ _ _ _ _
                      | exact transitionLab_ok _ _ _ _ _ _
                      | exact bridgeLab_ok _ _ _ _ _ _
                      | exact shearSpelling_ok _ _
                      | exact mode_ok _ _))

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_ok _ _ _ _
                                                                                     | exact sa_ok _ _ _ _
                                                                                     | exact localLab_ok _ _ _ _ _
                                                                                     | exact transitionLab_ok _ _ _ _ _ _
                                                                                     | exact bridgeLab_ok _ _ _ _ _ _
                                                                                     | exact shearSpelling_ok _ _
                                                                                     | exact mode_ok _ _)))))))))

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_ok _ _ _ _
        | exact sa_ok _ _ _ _
        | exact localLab_ok _ _ _ _ _
        | exact transitionLab_ok _ _ _ _ _ _
        | exact bridgeLab_ok _ _ _ _ _ _
        | exact shearSpelling_ok _ _
        | exact mode_ok _ _)))))

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_ok _ _ _ _ _ _) (bridgeLab_ok _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_ok _ _ _ _ _ _) (bridgeLab_ok _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; ((
                       repeat (with_reducible first
                           | assumption
                           | apply ite_stem
                           | apply withFace_none_stem
                           | apply withFace_some_stem
                           | apply tile2_stem
                           | apply tile3_stem
                           | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                 with_reducible first
                         | exact lo_ok _ _ _ _
                         | exact sa_ok _ _ _ _
                         | exact localLab_ok _ _ _ _ _
                         | exact transitionLab_ok _ _ _ _ _ _
                         | exact bridgeLab_ok _ _ _ _ _ _
                         | exact shearSpelling_ok _ _
                         | exact mode_ok _ _)))))))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdm Tile.Construction.Family.FSide.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_ok _ _ _ _
        | exact sa_ok _ _ _ _
        | exact localLab_ok _ _ _ _ _
        | exact transitionLab_ok _ _ _ _ _ _
        | exact bridgeLab_ok _ _ _ _ _ _
        | exact shearSpelling_ok _ _
        | exact mode_ok _ _)))))

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => mode_ok _ _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact mode_ok _ _
  · exact lo_ok _ _ _ _
  · exact resetStartFork_ok _ _ _

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_ok _ _ _
                                             | exact nextLaunch_ok _ _ _
                                             | exact shearSpelling_ok _ _
                                             | exact tailEdge_ok _ _ _ _
                                             | exact tailFork_ok _ _ _
                                             | exact lowerStart_ok _ _ _ _
                                             | exact lowerEdge_ok _ _ _ _ _
                                             | exact westIn_ok _ _ _
                                             | exact westEdge_ok _ _ _ _
                                             | exact westArrive_ok _ _ _
                                             | exact upperStart_ok _ _ _
                                             | exact headEdge_ok _ _ _ _))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_ok _ _ _
                                             | exact nextLaunch_ok _ _ _
                                             | exact shearSpelling_ok _ _
                                             | exact tailEdge_ok _ _ _ _
                                             | exact tailFork_ok _ _ _
                                             | exact lowerStart_ok _ _ _ _
                                             | exact lowerEdge_ok _ _ _ _ _
                                             | exact westIn_ok _ _ _
                                             | exact westEdge_ok _ _ _ _
                                             | exact westArrive_ok _ _ _
                                             | exact upperStart_ok _ _ _
                                             | exact headEdge_ok _ _ _ _))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_ok _ _ _
                                             | exact nextLaunch_ok _ _ _
                                             | exact shearSpelling_ok _ _
                                             | exact tailEdge_ok _ _ _ _
                                             | exact tailFork_ok _ _ _
                                             | exact lowerStart_ok _ _ _ _
                                             | exact lowerEdge_ok _ _ _ _ _
                                             | exact westIn_ok _ _ _
                                             | exact westEdge_ok _ _ _ _
                                             | exact westArrive_ok _ _ _
                                             | exact upperStart_ok _ _ _
                                             | exact headEdge_ok _ _ _ _))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_ok _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
theorem tdm_source_exclusion_aux :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => OK ℓ) := by
  intro i e l h
  have hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

end FTdm

/-- **TDM source exclusion.** Every face label of every tile of the TDM component meets the
combined PROBE/reset/CHAIN source grammar `SourceOK heads`. -/
theorem tdm_source_exclusion :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ s => OK s) :=
  FTdm.tdm_source_exclusion_aux

end Tile.Construction.Family.FSide



end

-- source: Tile.Construction.Family.FSideTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FSide

namespace FTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem TileStem.ok {t : PhysicalTile 3 String} (h : TileStem t) : TileOK t :=
  fun e l hl => (h e l hl).ok

theorem allStem_nil : AllStem [] := by intro x hx; simp at hx

theorem allStem_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllStem a) (hb : AllStem b) : AllStem (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allStem_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileStem x.2) (hl : AllStem l) : AllStem (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allStem_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileStem (f a).2) : AllStem (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allStem_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllStem (f a)) : AllStem (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem allOK_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllOK a) (hb : AllOK b) : AllOK (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allOK_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileOK x.2) (hl : AllOK l) : AllOK (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allOK_nil : AllOK [] := by intro x hx; simp at hx

theorem allOK_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileOK (f a).2) : AllOK (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allOK_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllOK (f a)) : AllOK (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every TRAVEL source state name begins with `TRV`. -/
theorem trv_ssn (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV" ++ r := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  generalize Tile.Construction.Travel.TrvControl.stateName s = n
  cases n with
  | q c =>
    refine ⟨".q" ++ toString c, ?_⟩
    show "TRV.q" ++ toString c = _
    rw [← String.append_assoc, show ("TRV" ++ ".q" : String) = "TRV.q" by decide]
  | header m =>
    cases m
    all_goals first | exact ⟨".HD", by decide⟩ | exact ⟨".HT", by decide⟩
  | final k =>
    refine ⟨".END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, ?_⟩
    show "TRV.END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k = _
    rw [← String.append_assoc, show ("TRV" ++ ".END." : String) = "TRV.END." by decide]

/-- Every north17 station port of TRAVEL: parity, then the state-name root `TRV`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := trv_ssn s
    cases p <;>
      (dsimp only [northPortSpell, northBase, Tile.Construction.Travel.TrvSpelling.sourceStateName,
          paritySpell]
       ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                               repeat (first
                                   | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FSide.Pre.intro
                                                                (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _))))
                                   | with_reducible apply Stem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := trv_ssn c
    cases p <;>
      (dsimp only [northPortSpell, northBase, transitionTuple,
        Tile.Construction.Travel.TrvSpelling.sourceStateName, paritySpell]
       ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                               repeat (first
                                   | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FSide.Pre.intro
                                                                (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _))))
                                   | with_reducible apply Stem.append)))))))

/-- Every TRAVEL guide port: parity, then the state-name root. -/
theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : Stem (guidePortSpell p next g) := by
  obtain ⟨r, hr⟩ := trv_ssn next
  cases g <;> cases p <;> (dsimp only [guidePortSpell, paritySpell]; ((
                                                                         (simp only [hr, ↓reduceIte, ← String.append_assoc,
                                                                             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                             repeat (first
                                                                                                 | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                                          exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                                              (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                                              (List.prefix_refl _))))
                                                                                                 | with_reducible apply Stem.append)))))))

/-- Every TRAVEL route key name begins with `TRV`. -/
theorem trv_keyName_root (k : Tile.Construction.Travel.TrvKey.Key) :
    ∃ r, Tile.Construction.Travel.TrvKey.keyName k = "TRV" ++ r := by
  cases k with
  | contD => exact ⟨"cD", by decide⟩
  | contT => exact ⟨"cT", by decide⟩
  | nextD => exact ⟨"nD", by decide⟩
  | nextT => exact ⟨"nT", by decide⟩
  | delayD => exact ⟨"dlyD", by decide⟩
  | delayT => exact ⟨"dlyT", by decide⟩
  | tdmD => exact ⟨"tdmD", by decide⟩
  | tdmT => exact ⟨"tdmT", by decide⟩
  | tdn0 => exact ⟨"tdn0", by decide⟩
  | tdn1 => exact ⟨"tdn1", by decide⟩
  | tdn3 => exact ⟨"tdn3", by decide⟩

/-- The station reset start at either parity: the token is a `TRV…` key, `dormant-bad`, or
`dormant-TRV…`. -/
theorem trv_resetStartSpell_stem (p : Parity) (s : Tile.Construction.Travel.TrvControl.State) :
    Stem (resetStartSpell p s) := by
  obtain ⟨r, hr⟩ := trv_ssn s
  cases p <;>
    (dsimp only [resetStartSpell, paritySpell, resetTokenSpell]
     split
     · rename_i key _
       obtain ⟨t, ht⟩ := trv_keyName_root key
       ((
           (simp only [ht, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                               repeat (first
                                   | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FSide.Pre.intro
                                                                (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _))))
                                   | with_reducible apply Stem.append))))))
     · simp only [← String.append_assoc, String.reduceAppend]; (open Tile.Construction.Family.FSide.FTdn Tile.Construction.Passes.Tdn.Core in (
                                                                   repeat (first
                                                                       | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                      exact Tile.Construction.Family.FSide.Pre.intro
                                                                                          (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                          (List.prefix_refl _))))
                                                                       | with_reducible apply Stem.append)))
     · ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                               repeat (first
                                   | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FSide.Pre.intro
                                                                (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _))))
                                   | with_reducible apply Stem.append)))))))

theorem trv_resetStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (resetStart p k) := by
  obtain ⟨t, ht⟩ := trv_keyName_root k
  cases p <;> (dsimp only [resetStart, paritySpell]; ((
                                                         (simp only [ht, ↓reduceIte, ← String.append_assoc,
                                                             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.FSide.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                             repeat (first
                                                                                 | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                                          exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                              (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                              (List.prefix_refl _))))
                                                                                 | with_reducible apply Stem.append)))))))

/-- The literal key suffix `#TRV…`: last character not `]`, second-to-last not `F`. -/
theorem keySuffix_facts (k : Tile.Construction.Travel.TrvKey.Key) :
    2 ≤ ("#" ++ Tile.Construction.Travel.TrvKey.keyName k).toList.length ∧
      Tile.Construction.Family.ProbeTailOwnStrings.penult
          ("#" ++ Tile.Construction.Travel.TrvKey.keyName k) ≠ some 'F' ∧
      Tile.Construction.Family.ProbeTailOwnStrings.penult
          ("#" ++ Tile.Construction.Travel.TrvKey.keyName k) ≠ some 'e' := by
  cases k <;> decide

/-- **A keyed route label is `OK`** on the unframed nonclosed branch of its key suffix,
whatever its (possibly reset-head) prefix and fields. -/
theorem keyed_ok (k : Tile.Construction.Travel.TrvKey.Key) (base : String) : OK (keyed k base) := by
  obtain ⟨h1, h2, h3⟩ := keySuffix_facts k
  unfold keyed
  rw [String.append_assoc]
  exact suffix_okS base _ h1 h2 h3

theorem trv_routeLabel_ok (k : Tile.Construction.Travel.TrvKey.Key) (family : String)
    (fields : List String) :
    OK (routeLabel k family fields) := by
  unfold routeLabel
  exact keyed_ok k _

theorem trv_tailEdge_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    OK (tailEdge p k i) := trv_routeLabel_ok _ _ _

theorem trv_tailFork_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    OK (tailFork p k) := trv_routeLabel_ok _ _ _

theorem trv_lowerStart_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool) :
    OK (lowerStart p k b) := trv_routeLabel_ok _ _ _

theorem trv_lowerEdge_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    OK (lowerEdge p k b i) := trv_routeLabel_ok _ _ _

theorem trv_westIn_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    OK (westIn p k) := trv_routeLabel_ok _ _ _

theorem trv_westEdge_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    OK (westEdge p k i) := trv_routeLabel_ok _ _ _

theorem trv_westArrive_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    OK (westArrive p k) := trv_routeLabel_ok _ _ _

theorem trv_upperStart_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    OK (upperStart p k) := trv_routeLabel_ok _ _ _

theorem trv_headEdge_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    OK (headEdge p k i) := trv_routeLabel_ok _ _ _

/-- A TDN launch `lo[<parity>,<parity>:kTDN.<pass>,3]`. -/
theorem trv_tdnLaunch_stem (q : Parity) (n : Nat) : Stem (tdnLaunch q n) := by
  cases q <;> (dsimp only [tdnLaunch, paritySpell]
               simp only [← String.append_assoc, String.reduceAppend]; (open Tile.Construction.Family.FSide.FTdn Tile.Construction.Passes.Tdn.Core in (
                                                                           repeat (first
                                                                               | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FSide Tile.Construction.Family.OwnedCore in (
                                                                                              exact Tile.Construction.Family.FSide.Pre.intro
                                                                                                  (Tile.Construction.Family.FSide.sep_of_list rfl (by decide +kernel))
                                                                                                  (List.prefix_refl _))))
                                                                               | with_reducible apply Stem.append))))

/-- Every receiver launch: TRV and TDN launches are stems, DELAY and TDM launches end with
their mode letter. -/
theorem trv_nextLaunch_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    OK (nextLaunch p k) := by
  cases k
  · exact (trv_northPort_stem (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3)).ok
  · exact (trv_northPort_stem (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3)).ok
  · exact (trv_northPort_stem (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3)).ok
  · exact (trv_northPort_stem (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3)).ok
  · exact FDly.mode_ok (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~") _
  · exact FDly.mode_ok (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~") _
  · exact FTdm.TdmHard.lo_ok _ _ _ _
  · exact FTdm.TdmHard.lo_ok _ _ _ _
  · exact (trv_tdnLaunch_stem _ _).ok
  · exact (trv_tdnLaunch_stem _ _).ok
  · exact (trv_tdnLaunch_stem _ _).ok

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : Stem g₁) (h₂ : Stem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_readerTile_stem (p : Parity) (s : State) (b : Bool) (r : Role) :
    TileStem (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact trv_northPort_stem _

theorem trv_rawStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (rawStorePiece p s b) := by
  have hn := trv_northPort_stem
  unfold rawStorePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append (allStem_append
    (allStem_cons ?_ allStem_nil) ?_) (allStem_cons ?_ (allStem_cons ?_ allStem_nil)))
    (allStem_map _ _ ?_)) ?_
  · dsimp only [startTile]; split_ifs <;> exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
    · exact allStem_nil
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · intro i _; exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · simp only [oddTerminal]
      repeat (first | exact allStem_nil |
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ‹_› |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    · simp only [evenTerminal]
      repeat (first | exact allStem_nil |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)

theorem trv_changedStoreTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact ht e l h

theorem trv_nativeStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  dsimp only
  apply allStem_flatMap
  intro x hx
  obtain ⟨q, t⟩ := x
  have ht : TileStem t := trv_rawStorePiece_stem p s b _ hx
  dsimp only
  split_ifs
  · exact allStem_cons (trv_tile2_stem _ _ _ _ (trv_northPort_stem _) (trv_northPort_stem _))
      (allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil)
  · exact allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil

theorem trv_returnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact trv_northPort_stem _

theorem trv_changedReturnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact trv_returnTile_stem p s b i e l h

theorem trv_changedLoTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h; exact trv_guidePort_stem _ _ _)
    | exact ht e l h

theorem trv_nativeReturnPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeReturnPiece p s b) := by
  have hn := trv_northPort_stem
  unfold nativeReturnPiece
  refine allStem_append ?_ ?_
  · unfold nativeReturnPath
    dsimp only
    apply allStem_flatMap
    intro i _
    split_ifs
    · exact allStem_cons (trv_changedReturnTile_stem p s b i)
        (allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil)
    · exact allStem_cons (trv_changedReturnTile_stem p s b i) allStem_nil
  · apply allStem_map
    intro x hx
    obtain ⟨q, t⟩ := x
    apply trv_changedLoTile_stem
    have hl : AllStem (if p = .odd then oddLoTail p s b else evenLoTail p s b) := by
      split_ifs
      · simp only [oddLoTail]
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
      · simp only [evenLoTail]
        repeat (first | exact allStem_nil |
          refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    exact hl _ hx

theorem trv_guideTile_stem (p : Parity) (next : State) (i : Fin 63) :
    TileStem (guideTile p next i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact trv_guidePort_stem _ _ _

theorem trv_forkTile_stem (p : Parity) (s : State) (b : Bool) :
    TileStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact trv_guidePort_stem _ _ _
  · exact trv_northPort_stem _
  · exact trv_resetStartSpell_stem _ _

/-- Every placed tile of a TRAVEL station has only stemmed labels. -/
theorem trv_stationPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (stationPiece p s b) := by
  unfold stationPiece nativeStationPiece
  refine allStem_append (allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_)
    (allStem_cons (trv_forkTile_stem p s b) allStem_nil)
  · unfold readerPiece
    exact allStem_map _ _ (fun r _ => trv_readerTile_stem p s b r)
  · exact trv_nativeStorePiece_stem p s b
  · exact trv_nativeReturnPiece_stem p s b
  · unfold guidePiece
    exact allStem_map _ _ (fun i _ => trv_guideTile_stem p _ i)

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

theorem trv_serialTile_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length)
    (hin : OK incoming) (hedge : ∀ n, OK (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → OK g) :
    TileOK (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  cases finalPort with
  | none =>
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
  | some dg =>
    obtain ⟨d₀, g₀⟩ := dg
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hfin d₀ _ rfl)

theorem trv_serialPiece_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : OK incoming) (hedge : ∀ n, OK (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → OK g) :
    AllOK (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allOK_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : OK a) (hb : OK b) :
    TileOK (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_westTile_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Fin 30) :
    TileOK (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_ok _ _
    · exact trv_westEdge_ok _ _ _
  · split
    · exact trv_westEdge_ok _ _ _
    · exact trv_westArrive_ok _ _

theorem trv_threeTile_stem (a b c : String) (ha : OK a) (hb : OK b) (hc : OK c) :
    TileOK (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only OK labels. -/
theorem trv_routePiece_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (n0 : Fin 5) :
    AllOK (routePiece p k n0) := by
  unfold routePiece
  dsimp only
  refine allOK_append (allOK_append (allOK_append ?_ ?_) ?_) ?_
  · unfold tailPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_resetStart_stem p k).ok
      (trv_tailEdge_ok p k) (by intro d g h; cases h; exact trv_tailFork_ok p k)
  · exact allOK_cons (trv_threeTile_stem _ _ _ (trv_tailFork_ok p k)
      (trv_lowerStart_ok p k true) (trv_upperStart_ok p k)) allOK_nil
  · apply allOK_flatMap
    intro j _
    unfold segmentPiece
    dsimp only
    refine allOK_append (allOK_append ?_ ?_) ?_
    · unfold lowerPiece
      exact trv_serialPiece_stem _ _ _ _ _ (trv_lowerStart_ok p k _)
        (trv_lowerEdge_ok p k _) (by intro d g h; cases h; exact trv_westIn_ok p k)
    · unfold westPiece
      exact allOK_map _ _ (fun i _ => trv_westTile_stem p k i)
    · exact allOK_cons (trv_threeTile_stem _ _ _ (trv_westArrive_ok p k)
        (trv_lowerStart_ok p k false) (trv_upperStart_ok p k)) allOK_nil
  · unfold headPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_upperStart_ok p k)
      (trv_headEdge_ok p k) (by intro d g h; cases h; exact trv_nextLaunch_ok p k)

end TRVRoute

theorem trv_stationPiece_ok (p : Tile.Construction.Travel.TrvSpelling.Parity)
    (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) : AllOK (Tile.Construction.Travel.TrvStation.stationPiece p s b) :=
  fun x hx => (trv_stationPiece_stem p s b x hx).ok

end FTrv

/-- **TRAVEL source exclusion.** Every face label of the frame-zero TRAVEL family (stations and
the eleven keyed return routes) meets the combined PROBE/reset/CHAIN source grammar
`SourceOK heads`: a separated literal prefix, or (keyed route labels) an unframed nonclosed
key suffix. -/
theorem trv_source_exclusion :
    Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn
      (fun _ s => OK s) := by
  intro i e l h
  have ht : Tile.Construction.Travel.TrvFamily.trvFamily.gen i ∈
      Tile.Construction.Travel.TrvFamily.trvFamily.stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  generalize Tile.Construction.Travel.TrvFamily.trvFamily.gen i = t at ht h
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ :=
      (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp hs
    exact FTrv.trv_stationPiece_ok p u b (q, t) hm e l h
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    exact FTrv.trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt) e l h

end Tile.Construction.Family.FSide



end

-- source: Tile.Construction.Family.FSideSource
section

set_option autoImplicit false

namespace Tile.Construction.Family.FSide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- **The side-tag aware F source exclusion.** -/
theorem f_side_ok_proof (d : Direction 3) (g : FGlue) (hg :
    Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g) :
    OK g.1 := by
  rcases hg with (((⟨i, s, hf, rfl⟩ | ⟨i, a, hf, rfl⟩) | ⟨i, s, hf, rfl⟩) |
    ⟨i, s, hf, rfl⟩) | ⟨i, s, hf, rfl⟩
  · exact trv_source_exclusion i d s hf
  · exact dly_source_exclusion i d a hf
  · exact Tile.Construction.Family.FSideLft.lft_source_exclusion i d s hf
  · exact tdm_source_exclusion i d s hf
  · exact tdn_source_exclusion i d s hf

end Tile.Construction.Family.FSide



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.FSide in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Family.F0TaggedCore (FGlue render) in
theorem solution :
    ∀ (d : Direction 3) (g : FGlue) (hg :
    Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g),
    OK g.1 :=
  @Tile.Construction.Family.FSide.f_side_ok_proof
end
