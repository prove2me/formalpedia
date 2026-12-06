-- Prove2me | solution 1 for Tile.Construction.Travel.TrvRouteAdmitted.native
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:17:03.667737+00:00
-- url     : https://prove2.me/submissions/71978ce4-5f96-4d23-bfb3-b65ba4ff2a27

import Theorems.hex_ab.hex_f6.Thm_Tile_Construction_Travel_TrvLabelDir_recvDir_functional
import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Theorems.hex_93.hex_a4.Thm_Tile_Construction_Travel_TrvComponentOrient_route_cases
import Theorems.hex_82.hex_99.Thm_Tile_Construction_Travel_TrvComponentOrient_trv_oriented

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Travel.TrvKey
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvKey

theorem keyName_injective : Function.Injective keyName := by
  intro a b h
  cases a <;> cases b <;> simp [keyName] at h ⊢

end Tile.Construction.Travel.TrvKey



end

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

end Tile.Construction.Family.SelectKeyedRoute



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

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem faceF_mono {L L' : List Ent} (h : ∀ x ∈ L, x ∈ L') {en : Ent} {e : Direction 3}
    (hf : FaceF L en e) : FaceF L' en e := by
  rcases hf with h1 | h1 | ⟨l, hl, (⟨hp, n, hn, he⟩ | h2)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inl ⟨hp, n, h n hn, he⟩⟩)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inr h2⟩)

theorem faceOK_sound {en : Ent} {next : Option Ent} {e : Direction 3} {L : List Ent}
    (hn : ∀ n, next = some n → n ∈ L) (h : faceOK en next e = true) : FaceF L en e := by
  unfold faceOK at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨l, ht, ?_⟩
      cases hp : isPriv l
      · rw [hp] at h
        simp only [Bool.false_eq_true, if_false, beq_iff_eq] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [hp] at h
        simp only [if_true] at h
        cases next with
        | none => simp at h
        | some n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact Or.inl ⟨rfl, n, hn n rfl, h.1, h.2⟩

/-- Every entry of a checked station has an admissible receiving label and
the face grammar. -/
theorem stationCk_ents {p : Parity} {b final : Bool} :
    ∀ (pred : Pt) (L : List Ent), stationCk p b final pred L = true →
      ∀ en ∈ L, inOK p b en = true ∧ ∀ e, FaceF L en e
  | _, [], _ => by simp
  | pred, [en], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, fun e => faceOK_sound (by simp) (h.1.2 e (mem_dirs e))⟩
  | pred, en :: en' :: rest, h => by
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, fun e => faceOK_sound (by simp) (h2 e (mem_dirs e))⟩
    · obtain ⟨a, b'⟩ := stationCk_ents en.c (en' :: rest) h4 x hx
      exact ⟨a, fun e => faceF_mono (fun y hy => List.mem_cons_of_mem _ hy) (b' e)⟩

/-- In a list whose private receiving labels are distinct, the search for an
entry's private label finds that entry. -/
theorem find_inLab {L : List Ent} (hnd : (privLabs L).Nodup) {en : Ent} (hen : en ∈ L)
    (hp : isPriv (inLab en) = true) : L.find? (fun x => inLab x == inLab en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLab x = inLab en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_cases hxe : x = en
      · rw [hxe]
      · exfalso
        have hen' : en ∈ xs := by
          rcases List.mem_cons.mp hen with h | h
          · exact absurd h.symm hxe
          · exact h
        have hpx : isPriv (inLab x) = true := hx ▸ hp
        simp only [privLabs, List.map_cons, List.filter_cons, hpx, if_true] at hnd
        have hmem : inLab en ∈ (xs.map inLab).filter isPriv :=
          List.mem_filter.mpr ⟨List.mem_map_of_mem hen', hp⟩
        exact (List.nodup_cons.mp hnd).1 (hx ▸ hmem)
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLab h.symm) hx
        · exact h
      have hnd' : (privLabs xs).Nodup := by
        unfold privLabs at hnd ⊢
        simp only [List.map_cons, List.filter_cons] at hnd
        split_ifs at hnd
        · exact (List.nodup_cons.mp hnd).2
        · exact hnd
      exact ih hnd' hen'

attribute [local irreducible] stockG

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

theorem readerTile_eqT (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Travel.TrvReader.readerTile p s b r =
      relabel (spellT p s b) (readerTileL b (roleL r)) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Travel.TrvReader.readerTile, readerTileL, relabel, roleL] <;>
    split_ifs <;> rfl

theorem readerPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvReader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellT p s b)) := by
  simp only [Tile.Construction.Travel.TrvReader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eqT]
  cases b <;> rfl

theorem relabel_tile2T (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) =
      Tile.Construction.Travel.TrvStore.tile2 d₁ (g g₁) d₂ (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Travel.TrvStore.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStore.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  cases p <;>
  simp [Tile.Construction.Travel.TrvStore.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Travel.TrvStore.startTile, startTileL,
    Tile.Construction.Travel.TrvStore.startSecondTile, startSecondTileL,
    Tile.Construction.Travel.TrvStore.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Travel.TrvStore.northCornerTile, northCornerTileL,
    Tile.Construction.Travel.TrvStore.northRunTile, northRunTileL,
    Tile.Construction.Travel.TrvStore.evenTerminal, evenTerminalL,
    Tile.Construction.Travel.TrvStore.oddTerminal, oddTerminalL,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX,
    relabel_tile2T, spellT, spellW, baseT, baseT.storeEdgeT, Function.comp_def]

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem northShift_eqT : Tile.Construction.Travel.TrvStation.northShift =
    Tile.Construction.Passes.Lift.Lft1Station.northShift := rfl

theorem sourceStoreY_eqT : Tile.Construction.Travel.TrvStore.sourceStoreY =
    Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY := rfl

theorem storeX_eqT : Tile.Construction.Travel.TrvStore.storeX =
    Tile.Construction.Passes.Lift.Lft1Store.storeX := rfl

theorem changedStoreTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Travel.TrvStation.changedStoreTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Travel.TrvStation.changedStoreTile,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX]
  split_ifs <;> rfl

theorem storeBridge_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.storeBridge p s b =
      relabelMove (spellT p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Travel.TrvStation.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2T, Tile.Construction.Travel.TrvStore.storeX,
    Tile.Construction.Passes.Lift.Lft1Store.storeX]
  rfl

theorem nativeStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeStorePiece, rawStorePiece_eqT, nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [relabelMove, storeX_eqT, sourceStoreY_eqT, northShift_eqT]
  split_ifs with h <;>
    simp_all [relabelMove, changedStoreTile_eqT, storeBridge_eqT]

/-- The TRAVEL return path, re-indexed over the LIFT_1 return geometry.  This
is a definitional restatement: the TRAVEL and LIFT_1 return helpers have the
same bodies over the same `Tile.Construction.Passes.Delay.Return` list. -/
theorem nativeReturnPath_liftForm (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (List.finRange
          (Tile.Construction.Passes.Lift.Lft1Return.returnPoints p (written s b)).length).flatMap
        fun i =>
          let q := Tile.Construction.Passes.Lift.Lft1Return.returnPoint p (written s b) i
          let translated :=
            (Tile.Construction.Travel.TrvStation.northShift
                (Tile.Construction.Travel.TrvStore.sourceStoreY (written s b))
                (pos q.1 q.2.1 q.2.2),
              trvChangedReturnTileL p s b i)
          if Tile.Construction.Passes.Lift.Lft1Station.crossesDown p (written s b) i then
            [translated, Tile.Construction.Travel.TrvStation.returnBridge p s b]
          else [translated] := rfl

theorem nativeReturnPath_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [nativeReturnPath_liftForm, nativeReturnPathL, List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellT p s b) (changedReturnTileL p (written s b) i) =
      trvChangedReturnTileL p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL, trvChangedReturnTileL]
    split_ifs <;> rfl
  simp only [northShift_eqT, sourceStoreY_eqT]
  split_ifs with h
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Travel.TrvStation.returnBridge, relabel_tile2T,
      spellT, spellW, baseT]
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedLoTileL q t) =
      Tile.Construction.Travel.TrvStation.changedLoTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Travel.TrvStation.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eqT (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Travel.TrvReturn.oddLoTail p s b
      else Tile.Construction.Travel.TrvReturn.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellT p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Travel.TrvReturn.oddLoTail, oddLoTailL,
      Tile.Construction.Travel.TrvReturn.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2T, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeReturnPiece, nativeReturnPieceL, List.map_append,
    nativeReturnPath_eqT, loTail_eqT, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eqT]

/-- **The source TRAVEL station is the unsheared LIFT_1 local station**:
`Tile.Construction.Travel.TrvStation.stationPiece p s b` is
`Tile.Construction.Passes.Lift.Lift1J.stationPieceL` of shape `(p, b, written s b)` spelled in the
TRAVEL context `(p, s, b)`. -/
theorem stationPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.stationPiece, stationPieceL,
    Tile.Construction.Travel.TrvStation.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eqT, nativeStorePiece_eqT, nativeReturnPiece_eqT]
  congr 1
  · congr 1
    simp only [Tile.Construction.Travel.TrvGuide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Travel.TrvGuide.guideTile]
    split_ifs <;> simp_all [spellT, spellW, baseT, baseT.guidePortT,
      Tile.Construction.Travel.TrvGuide.incoming, Tile.Construction.Travel.TrvGuide.outgoing,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming,
          Tile.Construction.Passes.Lift.Lft1Guide.outgoing] <;>
      split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Travel.TrvStation.forkTile]
    split_ifs <;> rfl

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem tag'_priv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = true) : tag' p s b q l = .prv p s b l := by
  cases l <;> simp_all [isPriv, tag']

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem tag'_cur (p : Parity) (s : State) (b b' : Bool) (q q' : State) (l : LL)
    (h : isCur l = true) : tag' p s b q l = tag' p s b' q' l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, tag']
  | _ => simp_all [isCur, tag']

theorem tag'_nxt (p : Parity) (s s' : State) (b b' : Bool) (q : State) (l : LL)
    (h : isNxt l = true) : tag' p s b q l = tag' p s' b' q l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, tag']
  | _ => simp_all [isNxt, tag']

/-- Current-state labels are tagged independently of the bit and the successor. -/
theorem relabel_tag'_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (p : Parity)
    (s : State) (b b' : Bool) (q q' : State) :
    relabel (tag' p s b q) t = relabel (tag' p s b' q') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_cur p s b b' q q' l hl)

/-- Next-state labels are tagged independently of the current state and bit. -/
theorem relabel_tag'_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (p : Parity)
    (s s' : State) (b b' : Bool) (q : State) :
    relabel (tag' p s b q) t = relabel (tag' p s' b' q) t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_nxt p s s' b b' q l hl)

theorem loTile_nxt (p : Parity) (n : ℕ) (t : PhysicalTile 3 LL) (h : loTileL p n = some t) :
    allLab isNxt t = true := by
  unfold loTileL at h
  cases p <;> rcases n with _ | _ | _ | n <;>
    simp [loPieceL, evenLoTailL, oddLoTailL] at h <;> subst h <;> decide

theorem guideTile_nxt : ∀ i : Fin 63, allLab isNxt (guideTileL i) = true := by decide

theorem forkTile_nxt : allLab isNxt forkTileL = true := by decide

theorem readerTile_cur : ∀ (b : Bool) (r : Tile.Construction.Passes.Lift.Lft1Reader.Role),
    allLab isCur (readerTileL b r) = true := by decide

attribute [local irreducible] stockG

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ entsT p b w, inOK p b en = true ∧ ∀ e, FaceF (entsT p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

/-- **The receiving face of every station entry.**  In the context
`(p, s, b)`, the global label an entry receives has that entry (tagged) as
its unique receiver, on the entry's receiving face.  By cases on the label:
private labels by the search (distinct private labels); state-scoped labels
by their formula tile, whose tags agree because current-state tiles carry only
current-state labels and next-state tiles only next-state labels. -/
theorem recv_in (p : Parity) (s : State) (b : Bool) (hF : ShapeFacts p b (written s b))
    (en : Ent) (hen : en ∈ entsT p b (written s b)) :
    recvTile (tag p s b (inLab en)) = some (relabel (tag p s b) en.t) ∧
      dirG (tag p s b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag, tag'_priv _ _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp [tag]
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        have hnx : nxt = false := by simpa using hcond
        subst hnx
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', Bool.false_eq_true, if_false, recvTile, recvF, tagFor, if_true,
          Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag'_cur (readerTile_cur false .lu) _ _ _ _ _ _
      · have hnx : nxt = true := by simpa [hn] using hcond
        subst hnx
        simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', if_true, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag'_nxt (loTile_nxt p n en.t hr) p (step s b) s false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag'_cur hc p s false b (step s false) (step s b)]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      have hn : allLab isNxt en.t = true := by
        cases g with
        | entrance =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | edge i =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | fork =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact forkTile_nxt
      rw [relabel_tag'_nxt hn p (step s b) s false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

theorem dirG_tag_nonpriv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = false) : dirG (tag' p s b q l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag', dirG, dirF]
  | _ => simp_all [isPriv, tag', dirG]

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map relabel_relabel)

theorem entsT_map (p : Parity) (b w : Bool) :
    (entsT p b w).map (fun en => (P en.c, en.t)) = stationPieceL p b w := annotate_map _ _

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellT p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellT p s b := funext (spellG_tag p s b)

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := String.toList_inj.mp (by simpa using h)
  simpa using h'

@[simp] theorem toDigits_eq_iff (i j : ℕ) : Nat.toDigits 10 i = Nat.toDigits 10 j ↔ i = j :=
  ⟨toDigits_inj, fun h => h ▸ rfl⟩

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

/-- **Separation by literal heads.**  If a list of literal tags is pairwise prefix-incomparable,
two tagged lists that agree are headed by the same tag. -/
theorem sep_of_pairwise {tags : List (List Char)}
    (hpw : tags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a)
    {i j : ℕ} (hi : i < tags.length) (hj : j < tags.length) {r r' : List Char}
    (h : tags[i] ++ r = tags[j] ++ r') : i = j := by
  by_cases hne : i = j
  · exact hne
  exfalso
  have h1 : tags[i] <+: tags[j] ++ r' := h ▸ List.prefix_append _ _
  have h2 : tags[j] <+: tags[j] ++ r' := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).1 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).2 h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).2 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).1 h3

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- Every TRAVEL launch starts `c43-r1-north`. -/
theorem trv_launch_prefix (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) :
    ∃ rest : List Char, (Tile.Construction.Travel.TrvRoute.nextLaunch p k).toList =
      'c' :: '4' :: '3' :: '-' :: 'r' :: '1' :: '-' :: 'n' :: rest := by
  cases k <;>
  (dsimp only [Tile.Construction.Travel.TrvRoute.nextLaunch, Tile.Construction.Travel.TrvRoute.trvLaunch, Tile.Construction.Travel.TrvRoute.delayLaunch, Tile.Construction.Travel.TrvRoute.tdmLaunch, Tile.Construction.Travel.TrvRoute.tdnLaunch, Tile.Construction.Travel.TrvSpelling.northPortSpell, Tile.Construction.Travel.TrvSpelling.northBase, Tile.Construction.Passes.Delay.NorthSpelling.spell, Tile.Construction.Passes.Delay.NorthSpelling.portSpell, Tile.Construction.Passes.Delay.NorthSpelling.northBase, Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab, Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.Core.modeSpell] at ⊢) <;> simp []

/-- The ten heads are pairwise incomparable (45 literal prefix checks). -/
theorem tagsP_pairwise : tagsP.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeP_lt (a : Port) : codeP a < tagsP.length := by
  cases a <;> (dsimp only [codeP, tagsP]; decide)

/-- **Every port spelling starts with the head of its constructor.** -/
theorem portSpell_tag (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (a : Port) :
    ∃ r, (portSpell p k a).toList = tagsP[codeP a]'(codeP_lt a) ++ r := by
  rcases a with i | _ | (_ | _) | ⟨_ | _, i⟩ | _ | i | _ | _ | i | _
  case launch =>
    obtain ⟨rest, hr⟩ := trv_launch_prefix p k
    exact ⟨rest, by dsimp only [portSpell, Function.comp, portRL, spellRL, tagsP, codeP]; rw [hr]; rfl⟩
  all_goals
    (dsimp only [portSpell, Function.comp, portRL, spellRL, tagsP, codeP,
      Tile.Construction.Travel.TrvRoute.tailEdge, Tile.Construction.Travel.TrvRoute.tailFork,
      Tile.Construction.Travel.TrvRoute.lowerStart, Tile.Construction.Travel.TrvRoute.lowerEdge,
      Tile.Construction.Travel.TrvRoute.westIn, Tile.Construction.Travel.TrvRoute.westEdge,
      Tile.Construction.Travel.TrvRoute.westArrive, Tile.Construction.Travel.TrvRoute.upperStart,
      Tile.Construction.Travel.TrvRoute.headEdge, Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed, intercalate1, intercalate2, intercalate3, intercalate4]
     simp)

/-- **Equal port spellings come from the same constructor.** -/
theorem codeP_eq {p : Tile.Construction.Travel.J.Parity}
    {k : Tile.Construction.Travel.TrvKey.Key} {a b : Port}
    (h : (portSpell p k a).toList = (portSpell p k b).toList) : codeP a = codeP b := by
  obtain ⟨r, hr⟩ := portSpell_tag p k a
  obtain ⟨r', hr'⟩ := portSpell_tag p k b
  exact sep_of_pairwise tagsP_pairwise (codeP_lt a) (codeP_lt b) (hr ▸ hr' ▸ h)

/-- **The TRAVEL route spelling of one key is injective on the route ports.** -/
theorem portSpell_injective (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) : Function.Injective (portSpell p k) := by
  intro a b h
  have h' := congrArg String.toList h
  have hc := codeP_eq h'
  rcases a with i | _ | f | ⟨f, i⟩ | _ | i | _ | _ | i | _ <;>
  rcases b with i' | _ | f' | ⟨f', i'⟩ | _ | i' | _ | _ | i' | _ <;>
  first
    | rfl
    | (dsimp only [codeP] at hc; omega)
    | (cases p <;> (try cases f) <;> (try cases f') <;>
       (dsimp only [portSpell, Function.comp, portRL, spellRL,
         Tile.Construction.Travel.TrvRoute.tailEdge, Tile.Construction.Travel.TrvRoute.tailFork,
         Tile.Construction.Travel.TrvRoute.lowerStart, Tile.Construction.Travel.TrvRoute.lowerEdge,
         Tile.Construction.Travel.TrvRoute.westIn, Tile.Construction.Travel.TrvRoute.westEdge,
         Tile.Construction.Travel.TrvRoute.westArrive, Tile.Construction.Travel.TrvRoute.upperStart,
         Tile.Construction.Travel.TrvRoute.headEdge, Tile.Construction.Travel.TrvRoute.routeLabel,
         Tile.Construction.Travel.TrvRoute.keyed, Tile.Construction.Travel.TrvSpelling.paritySpell,
         intercalate1, intercalate2, intercalate3, intercalate4] at h') <;>
       simp (disch := decide) at h' ⊢ <;>
       first | rfl | exact Fin.ext h' | exact Fin.ext (toDigits_inj h') | exact congrArg _ (Fin.ext h'))

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

@[simp] theorem toString_str (s : String) : toString s = s := rfl

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

/-- **Every face label of the fixed local station blocks is in the alphabet** (eight fixed
station shapes, not a stock). -/
theorem ents_okL : ∀ (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool),
    ((ents p b w).all fun en =>
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okL l | none => true)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

theorem entsT_okT : ∀ (p : Tile.Construction.Travel.J.Parity) (b w : Bool),
    ((entsT p b w).all fun en =>
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okT l | none => true)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem trv_tag_canon (p : Tile.Construction.Travel.J.Parity) (s : State) (b : Bool) (l : LL)
    (hl : okT l = true) : CanonT (tag p s b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, tag', CanonT, okT, isCur, privBase]

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG recv_in dirG_tag_nonpriv allShapesT inFace_some spellG_comp_tag stationPiece_eqT entsT_map)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

/-- Every labelled face of an entry other than its receiving face is `(dirG γ).opposite`. -/
theorem face_out (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirG γ).opposite := by
  obtain ⟨-, hface⟩ := (allShapesT p b (written s b)).ent en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; cases h
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨l', hl', hcase⟩
    · rw [ht] at hb; cases hb
    · exact absurd hind he
    · rw [ht] at hl'
      have hll := Option.some.inj hl'
      subst hll
      rcases hcase with ⟨-, n, hn, he', hln⟩ | ⟨hp, he'⟩
      · rw [hln, (recv_in p s b (allShapesT p b (written s b)) n hn).2]
        exact he'
      · rw [tag, dirG_tag_nonpriv _ _ _ _ _ hp]
        exact he'

theorem strTile_eq (p : Parity) (s : State) (b : Bool) (en : Ent) :
    strTile p s b en = relabel spellG (relabel (tag p s b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

/-- Every face label of a station entry is canonical. -/
theorem face_canon (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT
        γ = true := by
  simp only [relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (Tile.Construction.Passes.Delay.SpellFaithful2.entsT_okT p b
      (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact Tile.Construction.Passes.Delay.SpellFaithful2.trv_tag_canon p s b l h2

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

theorem northPort_endsBr (x : NorthPort) : EndsBr (northPortSpell x) := by
  cases x
  all_goals
    unfold northPortSpell
    try unfold northBase
    apply endsBr_append
    exact endsBr_brbr

theorem guidePort_endsBr (p : Parity) (q : State) (g : GuidePort) :
    EndsBr (guidePortSpell p q g) := by
  cases g
  all_goals
    unfold guidePortSpell
    apply endsBr_append
    exact endsBr_br

theorem reset_endsBr (p : Parity) (q : State) : EndsBr (resetStartSpell p q) := by
  unfold resetStartSpell
  apply endsBr_append
  exact endsBr_br

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Travel.TrvLabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvLabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State StateName renderStateName stateName)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort paritySpell)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab spellG spellT baseT dirG portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (LL dirF)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr northPort_endsBr guidePort_endsBr reset_endsBr)

theorem char7_eq {c c' : Char} {L : String} (h : Char7 c L) (h' : Char7 c' L) : c = c' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  rw [hr] at hr'
  simp only [List.cons.injEq] at hr'
  exact hr'.2.2.2.2.2.2.2.1

theorem rst_c7 (p : Parity) (k : Key) : Char7 'r' (Tile.Construction.Travel.TrvRoute.resetStart p
    k) := by
  dsimp only [Char7, Tile.Construction.Travel.TrvRoute.resetStart]; simp []

theorem rst_endsBr (p : Parity) (k : Key) : EndsBr
    (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  unfold Tile.Construction.Travel.TrvRoute.resetStart
  apply endsBr_append
  exact endsBr_br

theorem launch_c7 (p : Parity) (k : Key) : Char7 'n'
    (Tile.Construction.Travel.TrvRoute.nextLaunch p k) :=
  Tile.Construction.Passes.Delay.SpellFaithful2.trv_launch_prefix p k

theorem notBr_append (a c : String) (hc : NotBr c) (hne : c.toList ≠ []) : NotBr (a ++ c) := by
  unfold NotBr at hc ⊢
  rw [String.toList_append, List.getLast?_append]
  cases h : c.toList.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
  | some x => rw [h] at hc; simpa using hc

theorem keyName_notBr (k : Key) : NotBr (keyName k) ∧ (keyName k).toList ≠ [] := by
  cases k <;> exact ⟨by unfold NotBr; decide, by decide⟩

theorem keyed_notBr (k : Key) (base : String) : NotBr
    (Tile.Construction.Travel.TrvRoute.keyed k base) := by
  unfold Tile.Construction.Travel.TrvRoute.keyed
  exact notBr_append _ _ (keyName_notBr k).1 (keyName_notBr k).2

theorem not_endsBr_notBr {L : String} (h1 : EndsBr L) (h2 : NotBr L) : False := h2 h1

/-- Every non-launch port label is keyed by its route key. -/
theorem port_keyed (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    ∃ base, portSpell p k π = Tile.Construction.Travel.TrvRoute.keyed k base := by
  cases π with
  | launch => exact absurd rfl hπ
  | tailEdge i => exact ⟨_, rfl⟩
  | tailFork => exact ⟨_, rfl⟩
  | resetLower f => cases f <;> exact ⟨_, rfl⟩
  | lowerEdge f i => cases f <;> exact ⟨_, rfl⟩
  | resetWestIn => exact ⟨_, rfl⟩
  | westEdge i => exact ⟨_, rfl⟩
  | resetArrive => exact ⟨_, rfl⟩
  | resetUpper => exact ⟨_, rfl⟩
  | headEdge i => exact ⟨_, rfl⟩

theorem port_notBr (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    NotBr (portSpell p k π) := by
  obtain ⟨base, hb⟩ := port_keyed p k π hπ
  rw [hb]
  exact keyed_notBr k base

/-- The three spelling classes of a canonical station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, baseT.guidePortT g, rfl⟩)
    | reset => exact Or.inr (Or.inr ⟨rfl, p, x, rfl⟩)
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        (baseT.storeEdgeT e), rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (Tile.Construction.Travel.TrvSpelling.transitionOf p
        s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        k o, rfl⟩
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ <;> rw [hg]
  · exact northPort_endsBr g
  · exact guidePort_endsBr p x g
  · exact reset_endsBr p x

theorem codeP_eq' {p p' : Parity} {k k' : Key} {a b : Port}
    (h : (portSpell p k a).toList = (portSpell p' k' b).toList) :
    Tile.Construction.Passes.Delay.SpellFaithful2.codeP a =
        Tile.Construction.Passes.Delay.SpellFaithful2.codeP b := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.portSpell_tag p k a
  obtain ⟨r', hr'⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.portSpell_tag p' k' b
  exact Tile.Construction.Passes.Delay.SpellFaithful2.sep_of_pairwise
      Tile.Construction.Passes.Delay.SpellFaithful2.tagsP_pairwise
    (Tile.Construction.Passes.Delay.SpellFaithful2.codeP_lt a)
        (Tile.Construction.Passes.Delay.SpellFaithful2.codeP_lt b) (hr ▸ hr' ▸ h)

/-- A port label against a reset start. -/
theorem port_rst (p : Parity) (k : Key) (π : Port) (p' : Parity) (k' : Key)
    (h : portSpell p k π = Tile.Construction.Travel.TrvRoute.resetStart p' k') : False := by
  by_cases hπ : π = .launch
  · subst hπ
    have H := launch_c7 p k
    rw [← show portSpell p k .launch = Tile.Construction.Travel.TrvRoute.nextLaunch p k from rfl, h]
        at H
    exact absurd (char7_eq (rst_c7 p' k') H) (by decide)
  · exact not_endsBr_notBr (h ▸ rst_endsBr p' k') (port_notBr p k π hπ)

end Tile.Construction.Travel.TrvLabelDir



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute stationPiece_eqT entsT_map recv_in allShapesT inFace_some)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_out face_canon EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir recvDir_functional NotBr)

theorem station_oriented (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) : Oriented (strTile p s b en) en.ind := by
  constructor
  · intro L h
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapesT p b (written s b)).ent en hen).1
    have hγ' : γ = tag p s b (inLab en) := by
      simp only [relabel, hin, Option.map_some, Option.some.injEq] at hγ
      exact hγ.symm
    subst hγ'
    exact Or.inl ⟨_, face_canon p s b en hen en.ind _ (by simp only [relabel, hin,
      Option.map_some]), rfl, (recv_in p s b (allShapesT p b (written s b)) en hen).2⟩
  · intro e L h he
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := face_out p s b en hen e γ hγ he
    refine Or.inl ⟨γ, face_canon p s b en hen e γ hγ, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

theorem recvR_inPort (π : Port) (r : Role) (h : recvR π = .role r) : π = inPort r := by
  cases π with
  | tailEdge i => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | tailFork => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | resetLower ph => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | lowerEdge ph i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | resetWestIn => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | westEdge i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | resetArrive => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | resetUpper => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | headEdge i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | launch => simp [recvR] at h

theorem recvR_of_inPort (r : Role) : recvR (inPort r) = .role r := by
  cases r with
  | tailRest i => rfl
  | tailFork => rfl
  | lower ph i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | west i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | middleFork => rfl
  | head i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega

theorem role_in (p : Parity) (k : Key) (r : Role) :
    roleTile p k r (inR r) = some (portSpell p k (inPort r)) := by
  have h := Tile.Construction.Passes.Out.BtermLiftJ.recv_face (inPort r)
  rw [recvR_of_inPort] at h
  simp only [roleTile, relabel, inR]
  change (sourceFaces r (inDir (inPort r))).map (portSpell p k) = _
  rw [show sourceFaces r (inDir (inPort r)) = some (inPort r) from h]
  rfl

theorem role_oriented (p : Parity) (k : Key) (r : Role) : Oriented (roleTile p k r) (inR r) := by
  constructor
  · intro L h
    rw [role_in] at h
    cases h
    exact Or.inr (Or.inl ⟨p, k, inPort r, rfl, rfl⟩)
  · intro e L h he
    simp only [roleTile, relabel] at h
    obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r) e π hπ with ⟨hr, hd⟩ | hd
    · exact absurd (by rw [hd, recvR_inPort π r hr.symm]; rfl) he
    · refine Or.inr (Or.inl ⟨p, k, π, rfl, ?_⟩)
      rw [hd, Direction.opposite_opposite]

theorem tail0_ym (p : Parity) (k : Key) :
    tail0Tile p k ym = some (Tile.Construction.Travel.TrvRoute.resetStart p k) := rfl

theorem tail0_oriented (p : Parity) (k : Key) : Oriented (tail0Tile p k) ym := by
  constructor
  · intro L h
    rw [tail0_ym] at h
    cases h
    exact Or.inr (Or.inr ⟨p, k, rfl, rfl⟩)
  · intro e L h he
    simp only [tail0Tile, relabel, tail0RL] at h
    split_ifs at h with h1 h2
    · exact absurd h1 he
    · subst h2
      cases h
      refine Or.inr (Or.inl ⟨p, k, .tailEdge 0, rfl, rfl⟩)
    · cases h

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

theorem keyName_fs (k : Key) :
    (keyName k).toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ (keyName k).toList.length := by
  cases k <;> exact ⟨by decide, by decide⟩

theorem keyed_fs (k : Key) (base : String) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.keyed k base) := by
  unfold Tile.Construction.Travel.TrvRoute.keyed
  exact fs_append _ _ (keyName_fs k).1 (keyName_fs k).2

theorem tilde_fs (m : String) (hm : m = "~D" ∨ m = "~T") :
    m.toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ m.toList.length := by
  rcases hm with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem launch_fs (p : Parity) (k : Key) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
  cases k
  case contD | nextD => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case contT | nextT => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case delayD =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "D")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~D" (Or.inl (by decide))).1
        (tilde_fs "~D" (Or.inl (by decide))).2
  case delayT =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "T")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~T" (Or.inr (by decide))).1
        (tilde_fs "~T" (Or.inr (by decide))).2
  case tdmD =>
    show FrameSafe (_ ++ (if false = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  case tdmT =>
    show FrameSafe (_ ++ (if true = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  all_goals
    left
    unfold Tile.Construction.Travel.TrvRoute.nextLaunch Tile.Construction.Travel.TrvRoute.tdnLaunch
    apply endsBr_append
    unfold EndsBr; decide

theorem recvDir_fs {L : String} {d : Direction 3} (h : RecvDir L d) : FrameSafe L := by
  rcases h with ⟨γ, hγ, rfl, -⟩ | ⟨p, k, π, rfl, -⟩ | ⟨p, k, rfl, -⟩
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.station_endsBr γ hγ)
  · by_cases hπ : π = .launch
    · subst hπ; exact launch_fs p k
    · obtain ⟨base, hb⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed p k π hπ
      rw [hb]; exact keyed_fs k base
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.rst_endsBr p k)

theorem suffix_facts (j : Fin 4) (hj : j.val ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) ∧
    (Tile.Construction.Frames.Frozen.suffix j).toList.reverse[1]? = some 'F' ∧
    2 ≤ (Tile.Construction.Frames.Frozen.suffix j).toList.length := by
  fin_cases j
  · exact absurd rfl hj
  all_goals exact ⟨by decide, by decide, by decide⟩

theorem lastChar_ne (j : Fin 4) (hj : j.val ≠ 0) :
    Tile.Construction.Travel.TrvStationOrient.lastChar j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem label_last_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.getLast?_append, (suffix_facts j hj).1]
  rfl

theorem label_second_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.reverse[1]? = some 'F' := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; have := (suffix_facts j hj).2.2; omega)]
  exact (suffix_facts j hj).2.1

theorem not_fs_label (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    ¬ FrameSafe (Tile.Construction.Frames.Frozen.label j a) := by
  rintro (h | h)
  · unfold EndsBr at h
    rw [label_last_ne0 j hj a] at h
    exact lastChar_ne j hj (Option.some.inj h)
  · exact h (label_second_ne0 j hj a)

theorem label_zero_eq (j : Fin 4) (hj : j.val = 0) (a : String) :
    Tile.Construction.Frames.Frozen.label j a = a := by
  have : j = 0 := Fin.ext hj
  subst this
  exact Tile.Construction.Frames.Frozen.label_zero a

/-- A framed label whose base is frame-safe determines its frame and its base. -/
theorem frame_eq {a c : String} {j j' : Fin 4} (ha : FrameSafe a) (hc : FrameSafe c)
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' c) :
        j = j' ∧ a = c := by
  have hjj : j = j' := by
    by_cases hj : j.val = 0 <;> by_cases hj' : j'.val = 0
    · exact Fin.ext (hj.trans hj'.symm)
    · rw [label_zero_eq j hj] at h
      exact absurd (h ▸ ha) (not_fs_label j' hj' c)
    · rw [label_zero_eq j' hj'] at h
      exact absurd (h ▸ hc) (not_fs_label j hj a)
    · have h1 := label_last_ne0 j hj a
      rw [h, label_last_ne0 j' hj' c] at h1
      have h2 := Option.some.inj h1
      revert h2 hj hj'
      fin_cases j <;> fin_cases j' <;> decide
  subst hjj
  exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩

/-- **The three kinds of TRAVEL tiles.** -/
theorem mem_trv_cases (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    (∃ p s b en, en ∈ entsT p b (written s b) ∧ t = strTile p s b en) ∨
    (∃ p k r, t = roleTile p k r) ∨ (∃ p k, t = tail0Tile p k) := by
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · left
    obtain ⟨p, s, b, q, h⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp
        hs
    rw [stationPiece_eqT, ← entsT_map, List.map_map] at h
    obtain ⟨en, hen, he⟩ := List.mem_map.mp h
    exact ⟨p, s, b, en, hen, (congrArg Prod.snd he).symm⟩
  · exact Or.inr (route_cases t hr)

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq)

theorem of_trv {T : PhysicalTile 3 String} {i : Direction 3}
    (h : Tile.Construction.Travel.TrvComponentOrient.Oriented T i) :
    OrientedBy Tile.Construction.Travel.TrvLabelDir.RecvDir T i := h

theorem trv_functional : Functional Tile.Construction.Travel.TrvLabelDir.RecvDir :=
  fun _ _ _ h h' => Tile.Construction.Travel.TrvLabelDir.recvDir_functional h h'

theorem trv_safe : Safe Tile.Construction.Travel.TrvLabelDir.RecvDir :=
  fun _ _ h => Tile.Construction.Travel.TrvComponentOrient.recvDir_fs h

theorem oriented_fs {R : String → Direction 3 → Prop} (hS : Safe R) {T : PhysicalTile 3 String}
    {i : Direction 3} (hT : OrientedBy R T i) (d : Direction 3) (a : String) (h : T d = some a) :
    FrameSafe a := by
  by_cases hd : d = i
  · subst hd; exact hS _ _ (hT.1 a h)
  · exact hS _ _ (hT.2 d a h hd)

end Tile.Construction.Family.FOrientCore



end

-- source: Tile.Construction.Travel.TrvStationInverse
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationInverse

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvSpelling (northPortSpell guidePortSpell resetStartSpell)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Role Port)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG recvTile recv_in allShapesT ShapeFacts portSpell)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab inFace_some inOK isPriv)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_canon rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe frame_eq mem_trv_cases station_oriented role_oriented tail0_oriented roleTile tail0Tile tail0_ym inR role_in trv_oriented inPort)

open Tile.Construction.Travel.TrvLabelDir (RecvDir recvDir_functional station_class station_endsBr port_notBr rst_c7 char7_eq not_endsBr_notBr)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe oriented_fs of_trv trv_functional trv_safe)

/-- An oriented candidate that carries the label `label` on the query face `rot f d`
has `label` on its own input face `i`, in the query frame. -/
theorem input_from_query {R : String → Direction 3 → Prop}
    (functional : Functional R) (safe : Safe R)
    {t : PhysicalTile 3 String} {i : Direction 3}
    (oriented : OrientedBy R t i)
    (label : String) (d : Direction 3) (receiving : R label d)
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' t (rot f d) =
        some (Tile.Construction.Frames.Frozen.label f label)) :
    f' = f ∧ d = i ∧ t i = some label := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  -- keep the two components named: a `rfl` pattern would eliminate `label`
  obtain ⟨hframe, hlabel⟩ := frame_eq
    (oriented_fs safe oriented _ a ha) (safe label d receiving) labels
  rw [hframe, hlabel] at ha
  have actual : t d = some label := by
    simpa only [rot, Equiv.symm_apply_apply] using ha
  by_cases same : d = i
  · exact ⟨hframe, same, same ▸ actual⟩
  · have output := oriented.2 d label actual same
    have impossible := functional label d d.opposite receiving output
    exact (Direction.opposite_ne_self d impossible.symm).elim

/-- No keyed-route role is entered at the `launch` port: `inPort` is a
tail, lower, west, arrive or head port. -/
theorem inPort_ne_launch (r : Role) : inPort r ≠ Port.launch := by
  cases r with
  | tailRest i => simp [inPort]
  | tailFork => simp [inPort]
  | lower ph i => by_cases h : i.val = 0 <;> simp [inPort, h]
  | west i => by_cases h : i.val = 0 <;> simp [inPort, h]
  | middleFork => simp [inPort]
  | head i => by_cases h : i.val = 0 <;> simp [inPort, h]

end Tile.Construction.Travel.TrvStationInverse



end

-- source: Tile.Construction.Travel.TrvRouteInverse
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvRouteInverse

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvKey (Key keyName keyName_injective)

open Tile.Construction.Family.SelectKeyedRoute (Role Port Phase)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG recvTile recv_in allShapesT ShapeFacts portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab inFace_some inOK isPriv)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_canon rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe frame_eq mem_trv_cases station_oriented role_oriented tail0_oriented roleTile tail0Tile tail0_ym inR role_in recvR_of_inPort trv_oriented inPort)

open Tile.Construction.Travel.TrvLabelDir (RecvDir recvDir_functional station_endsBr port_notBr port_rst not_endsBr_notBr)

open Tile.Construction.Travel.TrvStationInverse (input_from_query inPort_ne_launch)

theorem lit_bracket : ("]").toList = [']'] := rfl

theorem paritySpell_toList_even :
    (paritySpell Tile.Construction.Passes.Delay.Control.Parity.even).toList = ['e'] := rfl

theorem paritySpell_toList_odd :
    (paritySpell Tile.Construction.Passes.Delay.Control.Parity.odd).toList = ['o'] := rfl

/-- `#` is not a decimal digit, so it is not in a numeral. -/
theorem hash_not_mem_toString (i : Nat) : '#' ∉ (toString i).toList := by
  have h : (toString i).toList = Nat.toDigits 10 i := by simp
  rw [h]
  exact fun hmem => absurd (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit i '#' hmem)
      (by decide)

theorem hash_free_first : '#' ∉ "first".toList := by decide

theorem hash_free_middle : '#' ∉ "middle".toList := by decide

/-- **The `#`-suffix of a `#`-free prefix is determined by the string.** -/
theorem hash_split : ∀ (c c' s s' : List Char), '#' ∉ c → '#' ∉ c' →
    c ++ '#' :: s = c' ++ '#' :: s' → s = s'
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: ys, s, s', _, hc', h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hmem : '#' ∈ y :: ys := by
        rw [← h.1]
        exact List.mem_cons_self
      exact absurd hmem hc'
  | x :: xs, [], s, s', hc, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hmem : '#' ∈ x :: xs := by
        rw [← h.1]
        exact List.mem_cons_self
      exact absurd hmem hc
  | x :: xs, y :: ys, s, s', hc, hc', h => by
      simp only [List.cons_append, List.cons.injEq] at h
      exact hash_split xs ys s s'
        (fun hmem => hc (List.mem_cons_of_mem x hmem))
        (fun hmem => hc' (List.mem_cons_of_mem y hmem)) h.2

/-- Parity is the character after a common literal head (two parity cases). -/
theorem parity_of_prefix {L m m' : List Char} {p p' : Parity}
    (h : L ++ (paritySpell p).toList ++ m = L ++ (paritySpell p').toList ++ m') : p = p' := by
  have h' : (paritySpell p).toList ++ m = (paritySpell p').toList ++ m' := by
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h
  cases p <;> cases p' <;>
    first
      | rfl
      | (exfalso
         rw [paritySpell_toList_even, paritySpell_toList_odd] at h'
         have hc := congrArg (List.head? (α := Char)) h'
         simp only [List.singleton_append, List.head?_cons] at hc
         exact absurd hc (by decide))

/-- The key is the `#`-suffix, since the prefix before `#` is `#`-free. -/
theorem key_of_base {b b' : List Char} (hb : '#' ∉ b) (hb' : '#' ∉ b') {k k' : Key}
    (h : b ++ '#' :: (keyName k).toList = b' ++ '#' :: (keyName k').toList) : k = k' :=
  keyName_injective (String.toList_injective (hash_split b b' _ _ hb hb' h))

/-- A `']'` after a `#`-free part stays `#`-free. -/
theorem hash_free_bracket {M : List Char} (hM : '#' ∉ M) : '#' ∉ (M ++ [']']) := by
  intro hmem
  rcases List.mem_append.mp hmem with h | h
  · exact hM h
  · exact absurd h (by simp)

/-- One more character. -/
theorem hash_free_cons (c : Char) {M : List Char} (hc : c ≠ '#') (hM : '#' ∉ M) :
    '#' ∉ (c :: M) := by
  intro hmem
  rcases List.mem_cons.mp hmem with h | h
  · exact hc h.symm
  · exact hM h

/-- **Parity and key from a common constructor head.**
Cancel the common head, read the parity, then cancel the parity as well; the
remaining `#`-free prefix is the argument part, so `#` yields the key. -/
theorem parity_key_of_heads {H M M' : List Char} {p p' : Parity} {k k' : Key}
    (h : H ++ (paritySpell p).toList ++ (M ++ ']' :: '#' :: (keyName k).toList) =
         H ++ (paritySpell p').toList ++ (M' ++ ']' :: '#' :: (keyName k').toList))
    (hM : '#' ∉ M) (hM' : '#' ∉ M') : p = p' ∧ k = k' := by
  obtain ⟨hp, hk⟩ : p = p' ∧ k = k' := by
    have hpar := parity_of_prefix (L := H) (m := M ++ ']' :: '#' :: (keyName k).toList)
      (m' := M' ++ ']' :: '#' :: (keyName k').toList) h
    have hcancel : M ++ ']' :: '#' :: (keyName k).toList =
        M' ++ ']' :: '#' :: (keyName k').toList := by
      rw [hpar] at h
      simpa only [List.append_assoc, List.append_cancel_left_eq] using h
    have hcanon : (M ++ [']']) ++ '#' :: (keyName k).toList =
        (M' ++ [']']) ++ '#' :: (keyName k').toList := by
      simpa only [List.append_assoc, List.singleton_append, lit_bracket] using hcancel
    exact ⟨hpar, key_of_base (hash_free_bracket hM) (hash_free_bracket hM') hcanon⟩
  exact ⟨hp, hk⟩

theorem base_tailEdge (p : Parity) (k : Key) (i : Fin 12) :
    (portSpell p k (.tailEdge i)).toList =
      "c43-r1-edge[tail,".toList ++ (paritySpell p).toList ++
        ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, Tile.Construction.Travel.TrvRoute.tailEdge,
    Tile.Construction.Travel.TrvRoute.routeLabel, Tile.Construction.Travel.TrvRoute.keyed,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
    String.toList_append, List.append_assoc]

theorem base_tailFork (p : Parity) (k : Key) :
    (portSpell p k (.tailFork)).toList =
      "c43-r1-reset-tail-fork[".toList ++ (paritySpell p).toList ++
        ([] ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, Tile.Construction.Travel.TrvRoute.tailFork,
    Tile.Construction.Travel.TrvRoute.routeLabel, Tile.Construction.Travel.TrvRoute.keyed,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
    String.toList_append, List.append_assoc]

theorem base_resetLower (p : Parity) (k : Key) (ph : Phase) :
    (portSpell p k (.resetLower ph)).toList =
      "c43-r1-reset-lower[".toList ++ (paritySpell p).toList ++
        ((',' :: (match ph with | .first => "first" | .middle => "middle").toList) ++
          ']' :: '#' :: (keyName k).toList) := by
  cases ph <;>
    simp [portSpell, Function.comp, portRL, spellRL, Tile.Construction.Travel.TrvRoute.lowerStart,
      Tile.Construction.Travel.TrvRoute.routeLabel, Tile.Construction.Travel.TrvRoute.keyed,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      String.toList_append, List.append_assoc]

theorem base_lowerEdge (p : Parity) (k : Key) (ph : Phase) (i : Fin 46) :
    (portSpell p k (.lowerEdge ph i)).toList =
      "c43-r1-edge[lower,".toList ++ (paritySpell p).toList ++
        ((',' :: ((match ph with | .first => "first" | .middle => "middle").toList ++
            ',' :: (toString i.val).toList)) ++ ']' :: '#' :: (keyName k).toList) := by
  cases ph <;>
    simp [portSpell, Function.comp, portRL, spellRL, Tile.Construction.Travel.TrvRoute.lowerEdge,
      Tile.Construction.Travel.TrvRoute.routeLabel, Tile.Construction.Travel.TrvRoute.keyed,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      String.toList_append, List.append_assoc]

theorem base_resetWestIn (p : Parity) (k : Key) :
    (portSpell p k (.resetWestIn)).toList =
      "c43-r1-reset-west-in[".toList ++ (paritySpell p).toList ++
        ([] ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, Tile.Construction.Travel.TrvRoute.westIn,
    Tile.Construction.Travel.TrvRoute.routeLabel, Tile.Construction.Travel.TrvRoute.keyed,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
    String.toList_append, List.append_assoc]

theorem base_westEdge (p : Parity) (k : Key) (i : Fin 29) :
    (portSpell p k (.westEdge i)).toList =
      "c43-r1-edge[west,".toList ++ (paritySpell p).toList ++
        ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, Tile.Construction.Travel.TrvRoute.westEdge,
    Tile.Construction.Travel.TrvRoute.routeLabel, Tile.Construction.Travel.TrvRoute.keyed,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
    String.toList_append, List.append_assoc]

theorem base_resetArrive (p : Parity) (k : Key) :
    (portSpell p k (.resetArrive)).toList =
      "c43-r1-reset-arrive[".toList ++ (paritySpell p).toList ++
        ([] ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, Tile.Construction.Travel.TrvRoute.westArrive,
    Tile.Construction.Travel.TrvRoute.routeLabel, Tile.Construction.Travel.TrvRoute.keyed,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
    String.toList_append, List.append_assoc]

theorem base_resetUpper (p : Parity) (k : Key) :
    (portSpell p k (.resetUpper)).toList =
      "c43-r1-reset-upper[".toList ++ (paritySpell p).toList ++
        ([] ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, Tile.Construction.Travel.TrvRoute.upperStart,
    Tile.Construction.Travel.TrvRoute.routeLabel, Tile.Construction.Travel.TrvRoute.keyed,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
    String.toList_append, List.append_assoc]

theorem base_headEdge (p : Parity) (k : Key) (i : Fin 50) :
    (portSpell p k (.headEdge i)).toList =
      "c43-r1-edge[head,".toList ++ (paritySpell p).toList ++
        ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) := by
  simp [portSpell, Function.comp, portRL, spellRL, Tile.Construction.Travel.TrvRoute.headEdge,
    Tile.Construction.Travel.TrvRoute.routeLabel, Tile.Construction.Travel.TrvRoute.keyed,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
    String.toList_append, List.append_assoc]

theorem recovery_tailEdge {p p' : Parity} {k k' : Key} (i : Fin 12) (i' : Fin 12)
    (h : portSpell p k (.tailEdge i) = portSpell p' k' (.tailEdge i')) :
    p = p' ∧ k = k' ∧ Port.tailEdge i = Port.tailEdge i' := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-edge[tail,".toList ++ (paritySpell p).toList ++
          ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-edge[tail,".toList ++ (paritySpell p').toList ++
          ((',' :: (toString i'.val).toList) ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_tailEdge p k i, base_tailEdge p' k' i'] at hl
    exact hl
  have hM : '#' ∉ (',' :: (toString i.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i.val)
  have hM' : '#' ∉ (',' :: (toString i'.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i'.val)
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit hM hM'
  refine ⟨hp, hk, ?_⟩
  rw [hp, hk] at h
  exact Tile.Construction.Passes.Delay.SpellFaithful2.portSpell_injective p' k' h

theorem recovery_tailFork {p p' : Parity} {k k' : Key}
    (h : portSpell p k (.tailFork) = portSpell p' k' (.tailFork)) :
    p = p' ∧ k = k' ∧ Port.tailFork = Port.tailFork := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-reset-tail-fork[".toList ++ (paritySpell p).toList ++
          ([] ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-reset-tail-fork[".toList ++ (paritySpell p').toList ++
          ([] ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_tailFork p k, base_tailFork p' k'] at hl
    exact hl
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit (by simp) (by simp)
  exact ⟨hp, hk, rfl⟩

theorem recovery_resetLower {p p' : Parity} {k k' : Key} (ph ph' : Phase)
    (h : portSpell p k (.resetLower ph) = portSpell p' k' (.resetLower ph')) :
    p = p' ∧ k = k' ∧ Port.resetLower ph = Port.resetLower ph' := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-reset-lower[".toList ++ (paritySpell p).toList ++
          ((',' :: (match ph with | .first => "first" | .middle => "middle").toList) ++
            ']' :: '#' :: (keyName k).toList) =
        "c43-r1-reset-lower[".toList ++ (paritySpell p').toList ++
          ((',' :: (match ph' with | .first => "first" | .middle => "middle").toList) ++
            ']' :: '#' :: (keyName k').toList) := by
    rw [base_resetLower p k ph, base_resetLower p' k' ph'] at hl
    exact hl
  have hM : '#' ∉ (',' :: (match ph with | .first => "first" | .middle => "middle").toList) := by
    cases ph
    · exact hash_free_cons _ (by decide) hash_free_first
    · exact hash_free_cons _ (by decide) hash_free_middle
  have hM' : '#' ∉ (',' :: (match ph' with | .first => "first" | .middle => "middle").toList) := by
    cases ph'
    · exact hash_free_cons _ (by decide) hash_free_first
    · exact hash_free_cons _ (by decide) hash_free_middle
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit hM hM'
  refine ⟨hp, hk, ?_⟩
  rw [hp, hk] at h
  exact Tile.Construction.Passes.Delay.SpellFaithful2.portSpell_injective p' k' h

theorem recovery_lowerEdge {p p' : Parity} {k k' : Key} (ph ph' : Phase)
    (i : Fin 46) (i' : Fin 46)
    (h : portSpell p k (.lowerEdge ph i) = portSpell p' k' (.lowerEdge ph' i')) :
    p = p' ∧ k = k' ∧ Port.lowerEdge ph i = Port.lowerEdge ph' i' := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-edge[lower,".toList ++ (paritySpell p).toList ++
          ((',' :: ((match ph with | .first => "first" | .middle => "middle").toList ++
              ',' :: (toString i.val).toList)) ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-edge[lower,".toList ++ (paritySpell p').toList ++
          ((',' :: ((match ph' with | .first => "first" | .middle => "middle").toList ++
              ',' :: (toString i'.val).toList)) ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_lowerEdge p k ph i, base_lowerEdge p' k' ph' i'] at hl
    exact hl
  have hM : '#' ∉ (',' :: ((match ph with | .first => "first" | .middle => "middle").toList ++
      ',' :: (toString i.val).toList)) := by
    refine hash_free_cons _ (by decide) ?_
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · cases ph
      · exact hash_free_first h
      · exact hash_free_middle h
    · exact hash_free_cons _ (by decide) (hash_not_mem_toString i.val) h
  have hM' : '#' ∉ (',' :: ((match ph' with | .first => "first" | .middle => "middle").toList ++
      ',' :: (toString i'.val).toList)) := by
    refine hash_free_cons _ (by decide) ?_
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · cases ph'
      · exact hash_free_first h
      · exact hash_free_middle h
    · exact hash_free_cons _ (by decide) (hash_not_mem_toString i'.val) h
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit hM hM'
  refine ⟨hp, hk, ?_⟩
  rw [hp, hk] at h
  exact Tile.Construction.Passes.Delay.SpellFaithful2.portSpell_injective p' k' h

theorem recovery_resetWestIn {p p' : Parity} {k k' : Key}
    (h : portSpell p k (.resetWestIn) = portSpell p' k' (.resetWestIn)) :
    p = p' ∧ k = k' ∧ Port.resetWestIn = Port.resetWestIn := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-reset-west-in[".toList ++ (paritySpell p).toList ++
          ([] ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-reset-west-in[".toList ++ (paritySpell p').toList ++
          ([] ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_resetWestIn p k, base_resetWestIn p' k'] at hl
    exact hl
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit (by simp) (by simp)
  exact ⟨hp, hk, rfl⟩

theorem recovery_westEdge {p p' : Parity} {k k' : Key} (i : Fin 29) (i' : Fin 29)
    (h : portSpell p k (.westEdge i) = portSpell p' k' (.westEdge i')) :
    p = p' ∧ k = k' ∧ Port.westEdge i = Port.westEdge i' := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-edge[west,".toList ++ (paritySpell p).toList ++
          ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-edge[west,".toList ++ (paritySpell p').toList ++
          ((',' :: (toString i'.val).toList) ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_westEdge p k i, base_westEdge p' k' i'] at hl
    exact hl
  have hM : '#' ∉ (',' :: (toString i.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i.val)
  have hM' : '#' ∉ (',' :: (toString i'.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i'.val)
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit hM hM'
  refine ⟨hp, hk, ?_⟩
  rw [hp, hk] at h
  exact Tile.Construction.Passes.Delay.SpellFaithful2.portSpell_injective p' k' h

theorem recovery_resetArrive {p p' : Parity} {k k' : Key}
    (h : portSpell p k (.resetArrive) = portSpell p' k' (.resetArrive)) :
    p = p' ∧ k = k' ∧ Port.resetArrive = Port.resetArrive := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-reset-arrive[".toList ++ (paritySpell p).toList ++
          ([] ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-reset-arrive[".toList ++ (paritySpell p').toList ++
          ([] ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_resetArrive p k, base_resetArrive p' k'] at hl
    exact hl
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit (by simp) (by simp)
  exact ⟨hp, hk, rfl⟩

theorem recovery_resetUpper {p p' : Parity} {k k' : Key}
    (h : portSpell p k (.resetUpper) = portSpell p' k' (.resetUpper)) :
    p = p' ∧ k = k' ∧ Port.resetUpper = Port.resetUpper := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-reset-upper[".toList ++ (paritySpell p).toList ++
          ([] ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-reset-upper[".toList ++ (paritySpell p').toList ++
          ([] ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_resetUpper p k, base_resetUpper p' k'] at hl
    exact hl
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit (by simp) (by simp)
  exact ⟨hp, hk, rfl⟩

theorem recovery_headEdge {p p' : Parity} {k k' : Key} (i : Fin 50) (i' : Fin 50)
    (h : portSpell p k (.headEdge i) = portSpell p' k' (.headEdge i')) :
    p = p' ∧ k = k' ∧ Port.headEdge i = Port.headEdge i' := by
  have hl := congrArg String.toList h
  have hsplit :
      "c43-r1-edge[head,".toList ++ (paritySpell p).toList ++
          ((',' :: (toString i.val).toList) ++ ']' :: '#' :: (keyName k).toList) =
        "c43-r1-edge[head,".toList ++ (paritySpell p').toList ++
          ((',' :: (toString i'.val).toList) ++ ']' :: '#' :: (keyName k').toList) := by
    rw [base_headEdge p k i, base_headEdge p' k' i'] at hl
    exact hl
  have hM : '#' ∉ (',' :: (toString i.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i.val)
  have hM' : '#' ∉ (',' :: (toString i'.val).toList) :=
    hash_free_cons _ (by decide) (hash_not_mem_toString i'.val)
  obtain ⟨hp, hk⟩ := parity_key_of_heads hsplit hM hM'
  refine ⟨hp, hk, ?_⟩
  rw [hp, hk] at h
  exact Tile.Construction.Passes.Delay.SpellFaithful2.portSpell_injective p' k' h

/-- **The non-launch port spelling determines parity, key and port.**  The
constructor is first recovered across contexts by the checked `codeP_eq'`
(different heads are incomparable; launches are excluded), then each
constructor's helper gives parity and key, and `portSpell_injective` finishes. -/
theorem portSpell_inj_full {p p' : Parity} {k k' : Key} {a b : Port}
    (ha : a ≠ Port.launch) (hb : b ≠ Port.launch)
    (h : portSpell p k a = portSpell p' k' b) : p = p' ∧ k = k' ∧ a = b := by
  have hc : Tile.Construction.Passes.Delay.SpellFaithful2.codeP a =
      Tile.Construction.Passes.Delay.SpellFaithful2.codeP b :=
    Tile.Construction.Travel.TrvLabelDir.codeP_eq' (congrArg String.toList h)
  -- constructor-directed: `a` selects the branch, `b` is compared inside it, mismatched
  -- `codeP` heads are rejected first, and only the matching recovery is ever applied
  rcases a with i | _ | ph | ⟨ph, i⟩ | _ | i | _ | _ | i | _
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeP] at hc; omega)
      | exact recovery_tailEdge i i' h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeP] at hc; omega)
      | exact recovery_tailFork h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeP] at hc; omega)
      | exact recovery_resetLower ph ph' h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeP] at hc; omega)
      | exact recovery_lowerEdge ph ph' i i' h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeP] at hc; omega)
      | exact recovery_resetWestIn h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeP] at hc; omega)
      | exact recovery_westEdge i i' h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeP] at hc; omega)
      | exact recovery_resetArrive h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeP] at hc; omega)
      | exact recovery_resetUpper h
  · rcases b with i' | _ | ph' | ⟨ph', i'⟩ | _ | i' | _ | _ | i' | _ <;>
      first
      | exact absurd rfl hb
      | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeP] at hc; omega)
      | exact recovery_headEdge i i' h
  · exact absurd rfl ha

theorem inPort_injective : Function.Injective inPort := by
  intro r r' h
  have h1 := congrArg Tile.Construction.Passes.Out.BtermLiftJ.recvR h
  rw [recvR_of_inPort, recvR_of_inPort] at h1
  exact Tile.Construction.Passes.Out.BtermLiftJ.RT.role.inj h1

theorem travel_role_inverse (p : Parity) (k : Key) (r : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) (f g : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile g t (rot f (inR r)) =
      some (Tile.Construction.Frames.Frozen.label f (portSpell p k (inPort r)))) :
    Tile.Construction.Frames.Frozen.tile g t = Tile.Construction.Frames.Frozen.tile f
        (roleTile p k r) := by
  have hRecv : RecvDir (portSpell p k (inPort r)) (inR r) :=
    Or.inr (Or.inl ⟨p, k, inPort r, rfl, rfl⟩)
  obtain ⟨i, hOrt, -⟩ := trv_oriented t ht
  obtain ⟨hgf, -, htface⟩ := input_from_query Tile.Construction.Family.FOrientCore.trv_functional
    Tile.Construction.Family.FOrientCore.trv_safe (Tile.Construction.Family.FOrientCore.of_trv hOrt)
    (portSpell p k (inPort r)) (inR r) hRecv f g face
  rw [hgf]
  have hRecvI : RecvDir (portSpell p k (inPort r)) i := hOrt.1 _ htface
  rcases mem_trv_cases t ht with ⟨p', s', b', en', hen', hteq⟩
    | ⟨p', k', r', hteq⟩ | ⟨p', k', hteq⟩
  · -- station: station labels end in `]`, a non-launch port label does not
    have hF' := allShapesT p' b' (written s' b')
    have hin' : inOK p' b' en' = true := (hF'.ent en' hen').1
    have hlab' : en'.t en'.ind = some (inLab en') := inFace_some hin'
    have hT : strTile p' s' b' en' i = some (portSpell p k (inPort r)) := by
      rw [← hteq]; exact htface
    have hind : en'.ind = i := by
      by_contra hne
      have hopp : RecvDir (portSpell p k (inPort r)) i.opposite :=
        (station_oriented p' s' b' en' hen').2 i _ hT (fun h => hne h.symm)
      exact Direction.opposite_ne_self i (recvDir_functional hopp hRecvI)
    rw [← hind] at hT
    have hSpell' : strTile p' s' b' en' en'.ind =
        some (spellG (tag p' s' b' (inLab en'))) := by
      rw [strTile_eq]
      simp only [relabel, hlab', Option.map_some]
    have hcanon' : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT (tag p' s' b' (inLab en')) =
        true :=
      face_canon p' s' b' en' hen' en'.ind (tag p' s' b' (inLab en'))
        (by simp only [relabel, hlab', Option.map_some])
    have heq : spellG (tag p' s' b' (inLab en')) = portSpell p k (inPort r) := by
      rw [hSpell'] at hT
      exact Option.some.inj hT
    exact (not_endsBr_notBr (heq ▸ station_endsBr _ hcanon')
      (port_notBr p k (inPort r) (inPort_ne_launch r))).elim
  · -- keyed role: parity, key and port are recovered, hence the whole tile
    have hT : roleTile p' k' r' i = some (portSpell p k (inPort r)) := by
      rw [← hteq]; exact htface
    have hind : inR r' = i := by
      by_contra hne
      have hopp : RecvDir (portSpell p k (inPort r)) i.opposite :=
        (role_oriented p' k' r').2 i _ hT (fun h => hne h.symm)
      exact Direction.opposite_ne_self i (recvDir_functional hopp hRecvI)
    rw [← hind, role_in p' k' r'] at hT
    have hport : portSpell p' k' (inPort r') = portSpell p k (inPort r) :=
      Option.some.inj hT
    obtain ⟨hp, hk, hπ⟩ := portSpell_inj_full (inPort_ne_launch r')
      (inPort_ne_launch r) hport
    have hr : r' = r := inPort_injective hπ
    rw [hteq, hp, hk, hr]
  · -- reset tail: input face `ym` proved from the orientation, never assumed
    have hT : tail0Tile p' k' i = some (portSpell p k (inPort r)) := by
      rw [← hteq]; exact htface
    have hiy : i = ym := by
      by_contra hne
      have hopp : RecvDir (portSpell p k (inPort r)) i.opposite :=
        (tail0_oriented p' k').2 i _ hT hne
      exact Direction.opposite_ne_self i (recvDir_functional hopp hRecvI)
    have hres : Tile.Construction.Travel.TrvRoute.resetStart p' k' = portSpell p k (inPort r) := by
      rw [hiy, tail0_ym p' k'] at hT
      exact Option.some.inj hT
    exact (port_rst p k (inPort r) p' k' hres.symm).elim

end Tile.Construction.Travel.TrvRouteInverse



end

-- source: Tile.Construction.Travel.TrvRouteAdmitted
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvRouteAdmitted

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp pos)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG allShapesT)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_canon rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr char7_eq rst_c7)

open Tile.Construction.Travel.TrvComponentOrient (roleTile tail0Tile inR inPort role_in recvDir_fs frame_eq)

open Tile.Construction.Travel.TrvStationInverse (inPort_ne_launch)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Family.OwnedCore

/-- Original membership, orientation and spelling determine the complete
actual role tile in the queried frame. -/
theorem native_proof (p : Parity) (k : Key) (role : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) (f j : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile j t (rot f (inR role)) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)))) :
    Tile.Construction.Frames.Frozen.tile j t = Tile.Construction.Frames.Frozen.tile f
        (roleTile p k role) :=
  Tile.Construction.Travel.TrvRouteInverse.travel_role_inverse p k role t ht f j face

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

end Tile.Construction.Travel.TrvRouteAdmitted



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Travel in
open Tile.Construction.Travel.TrvRouteAdmitted in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (ym yp xm xp zm zp pos) in
open Tile.Construction.Travel.TrvControl (State written) in
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG) in
open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK) in
open Tile.Construction.Travel.TrvStationOrient (strTile rot) in
open Tile.Construction.Travel.TrvLabelDir (RecvDir) in
open Tile.Construction.Travel.TrvComponentOrient (roleTile tail0Tile inR inPort) in
open Tile.Construction.Passes.Out.OutgoingSource in
theorem solution :
    ∀ (p : Parity) (k : Key) (role : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) (f j : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile j t (rot f (inR role)) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)))),
    Tile.Construction.Frames.Frozen.tile j t = Tile.Construction.Frames.Frozen.tile f
        (roleTile p k role) :=
  @Tile.Construction.Travel.TrvRouteAdmitted.native_proof
end
