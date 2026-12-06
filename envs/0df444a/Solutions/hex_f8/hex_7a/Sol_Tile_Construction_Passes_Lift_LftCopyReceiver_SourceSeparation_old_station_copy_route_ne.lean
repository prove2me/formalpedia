-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.old_station_copy_route_ne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:02:36.690833+00:00
-- url     : https://prove2.me/submissions/249b8f24-f3f8-4be0-8753-b7d1fdaff98e

import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.PaintLiftCopy
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftCopy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey setFace)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState identity_step copySpell copyTile copyStationPiece orderedPass setLastLaunch)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellG2 tag relabel relabelMove ents exitCell exitTile t0Tile routeG readerTileL liftDriver tx lastOf)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellWR baseR spellR luTileR eT headE mvS sh32 routeR TR txR Low)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.Construction.Passes.Lift.PaintLiftPass (copyLU)

noncomputable section

theorem copyBase_ne (p : Parity) (j : Pass) (mu : Mode) (l : LR) (hl : l ≠ .launch) :
    copyBase p j mu l = copySpell j mu (baseR p .D l) := by
  cases l <;> first | rfl | exact absurd rfl hl

section Lift3Launch

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell northPortSpell)

end Lift3Launch

end

end Tile.Construction.Passes.Lift.PaintLiftCopy



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Lift.Lft1RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR EntR allE eT eLo eW eH annotateR tagR dirR recvR inLabR spellR routeR txR TR LoR WR HR luE)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

theorem annotateR_mem : ∀ (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    ∀ en ∈ annotateR pr L, ∃ m ∈ L, en.t = m.2
  | _, [], en, hen => by simp [annotateR] at hen
  | pr, a :: rest, en, hen => by
    rcases List.mem_cons.mp hen with rfl | hen
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨m, hm, he⟩ := annotateR_mem _ rest en hen
      exact ⟨m, List.mem_cons_of_mem _ hm, he⟩

end Tile.Construction.Passes.Lift.Lft1RouteOrient



end

-- source: Tile.Construction.Passes.Lift.Lft1LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW dirG LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR dirR spellR spellWR baseR)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Travel.TrvLabelDir (Char7 NotBr)

/-- The four spelling classes of a canonical LIFT_1 station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) ∨
    (∃ g k, spellG γ = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (northPortSpell g)
        k) := by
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
    | guide g => exact Or.inr (Or.inl ⟨p, x, g, rfl⟩)
    | reset => exact Or.inr (Or.inr (Or.inl ⟨rfl, p, x, rfl⟩))
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (transitionOf p s b) e, rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (transitionOf p s b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (transitionOf p s b) e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (transitionOf p s b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (transitionOf p s b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (transitionOf p s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (transitionOf p s b) k o, rfl⟩
    | shear l k =>
      refine Or.inr (Or.inr (Or.inr ?_))
      cases l with
      | store e => exact ⟨.store (transitionOf p s b) e, k, rfl⟩
      | northPath n => exact ⟨.northPath (transitionOf p s b) n, k, rfl⟩
      | evenJog e => exact ⟨.evenJog (transitionOf p s b) e, k, rfl⟩
      | evenDrop e => exact ⟨.evenDrop (transitionOf p s b) e, k, rfl⟩
      | oddRepair n => exact ⟨.oddRepair (transitionOf p s b) n, k, rfl⟩
      | returnPath n => exact ⟨.returnPath (transitionOf p s b) n, k, rfl⟩
      | bridge k' o => exact ⟨.bridge (transitionOf p s b) k' o, k, rfl⟩
      | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
          Tile.Construction.Passes.Delay.SpellFaithful2.privBase])
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

end Tile.Construction.Passes.Lift.Lft1LabelDir



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem noHot_nat (n : Nat) : NoHot (toString n) := by
  intro c hc
  have hd : c.isDigit = true :=
    Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hc)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst c
    exact (by decide : ('L' : Char).isDigit ≠ true) hd
  · intro h
    subst c
    exact (by decide : ('T' : Char).isDigit ≠ true) hd
  · intro h
    subst c
    exact (by decide : ('~' : Char).isDigit ≠ true) hd

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)

open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp TBr LoBr)

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling

attribute [local irreducible] Old

end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar



end

-- source: Tile.Construction.Passes.Lift.LftCopyReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef)

theorem route_witness (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ actualE) :
    ∃ m ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2, m.2 = en.t := by
  have h2 : Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2 =
      Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
      ((Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
            Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
            (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0)) ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.HR := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR, List.range_succ, List.range_zero,
        List.nil_append,
      List.reverse_cons, List.reverse_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  simp only [actualE, List.mem_append] at hen
  rcases hen with (((h | h) | h) | h) | h
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    exact ⟨m, by rw [h2]; exact List.mem_append_right _ hm, same.symm⟩

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

theorem app {s t : String} (hs : NoTilde s) (ht : NoTilde t) : NoTilde (s ++ t) := by
  simpa only [NoTilde, String.toList_append, List.mem_append, not_or] using And.intro hs ht

theorem nat_field (n : Nat) : NoTilde (toString n) := by
  intro member
  exact (Tile.Construction.Passes.Lift.LftCopyGrammar.noHot_nat n '~' member).2.2 rfl

theorem par_field (p : Parity) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p) := by
  cases p <;> decide

theorem bit_field (b : Bool) : NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell
    b) := by
  cases b <;> decide

theorem edge_field (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e) := by cases e <;> decide

theorem final_field (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) := by cases k <;> decide

theorem state_field (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  change NoTilde (Tile.Construction.Passes.Lift.Lft1Control.renderStateName
      (Tile.Construction.Passes.Lift.Lft1Control.stateName s))
  generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = name
  cases name with
  | q n => exact app (by decide) (nat_field n)
  | header => decide
  | final k => exact app (by decide) (final_field k)

theorem tagged_field (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName p s) :=
  app (app (par_field p) (by decide)) (state_field s)

/-- A literal leaf: the tilde is not among its characters (`simp` reads the characters of the
literal; a non-literal field has no character list to read and the leaf fails). -/
theorem lit_field {s : String} (h : '~' ∉ s.toList) : NoTilde s := h

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple

theorem conditional {c : Prop} [Decidable c] {s t : String}
    (hs : NoTilde s) (ht : NoTilde t) : NoTilde (if c then s else t) := by split <;> assumption

theorem transition_field (tr : Tile.Construction.Passes.Lift.Lft1Spelling.Transition) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple tr) := by
  unfold Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple
  exact app (app (app (app (app (app (app (app (par_field tr.parity)
    (by decide)) (tagged_field tr.parity tr.current)) (by decide))
    (bit_field tr.readBit)) (by decide)) (bit_field tr.writtenBit)) (by decide))
    (tagged_field tr.parity tr.next)

theorem north_field (g : Tile.Construction.Passes.Lift.Lft1Spelling.NorthPort) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g) := by
  cases g <;>
    dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase]
  all_goals ((
                focus
                    ((repeat' (first
                      | assumption
                      | with_reducible_and_instances
                          apply Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.app
                      | with_reducible
                          apply @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.conditional
                      | with_reducible
                          exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.nat_field _
                      | with_reducible
                          exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.par_field _
                      | with_reducible
                          exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.bit_field _
                      | with_reducible
                          exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.edge_field _
                      | with_reducible
                          exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.state_field _
                      | with_reducible
                          exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.tagged_field _ _
                      | with_reducible
                          exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.key_field _
                      | with_reducible
                          exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.transition_field _
                      | exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.lit_field
                          (by simp))); done)))

theorem guide_field (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort) :
        NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell p s g) := by
  cases g <;> dsimp only
                  [Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell] <;> ((
                                                                                      focus
                                                                                          ((repeat' (first
                                                                                            | assumption
                                                                                            | with_reducible_and_instances
                                                                                                apply Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.app
                                                                                            | with_reducible
                                                                                                apply @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.conditional
                                                                                            | with_reducible
                                                                                                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.nat_field _
                                                                                            | with_reducible
                                                                                                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.par_field _
                                                                                            | with_reducible
                                                                                                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.bit_field _
                                                                                            | with_reducible
                                                                                                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.edge_field _
                                                                                            | with_reducible
                                                                                                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.state_field _
                                                                                            | with_reducible
                                                                                                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.tagged_field _ _
                                                                                            | with_reducible
                                                                                                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.key_field _
                                                                                            | with_reducible
                                                                                                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.transition_field _
                                                                                            | exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.lit_field
                                                                                                (by simp))); done)))

theorem reset_field (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s) := by
  have token : NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s) := by
    unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
    cases h : Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
    | none =>
      have prefix_free : NoTilde "dormant-" := by decide
      exact app prefix_free (state_field s)
    | some k => cases k <;> simp only [] <;> decide
  dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell]
  ((
      focus
          ((repeat' (first
            | assumption
            | with_reducible_and_instances
                apply Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.app
            | with_reducible
                apply @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.conditional
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.nat_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.par_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.bit_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.edge_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.state_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.tagged_field _ _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.key_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.transition_field _
            | exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.lit_field
                (by simp))); done)))

theorem shear_field (s : String) (n : Nat) (hs : NoTilde s) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s n) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  ((
      focus
          ((repeat' (first
            | assumption
            | with_reducible_and_instances
                apply Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.app
            | with_reducible
                apply @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.conditional
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.nat_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.par_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.bit_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.edge_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.state_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.tagged_field _ _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.key_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.transition_field _
            | exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.lit_field
                (by simp))); done)))

theorem old_station_no_tilde (g : GLab) (hg :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonB g = true) :
    NoTilde (spellG g) := by
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class g hg with
    ⟨port, eq⟩ | ⟨p,s,port,eq⟩ | ⟨_,p,s,eq⟩ | ⟨port,n,eq⟩
  · rw [eq]; exact north_field port
  · rw [eq]; exact guide_field p s port
  · rw [eq]; exact reset_field p s
  · rw [eq]; exact shear_field _ _ (north_field port)

theorem copy_has_tilde (j : Pass) (mu : Mode) (s : String) :
    '~' ∈ (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu s).toList := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by simp))

theorem shear_has_tilde (s : String) (n : Nat) (hs : '~' ∈ s.toList) :
    '~' ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s n).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr hs)))

theorem copy_route_has_tilde (p : Parity) (j : Pass) (mu : Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l) :
    '~' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l).toList := by
  induction l
  case launch => exact noLaunch.elim
  case missing => exact shallow.elim
  case shear a n ih =>
    have sa : Tile.Construction.Passes.Lift.SpellFaithful.Shallow a := by
      cases a <;> simp_all [Tile.Construction.Passes.Lift.SpellFaithful.Shallow,
          Tile.Construction.Passes.Lift.SpellFaithful.NotShear]
    exact shear_has_tilde _ n (ih sa noLaunch)
  all_goals
    change '~' ∈ (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu _).toList
    rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase_ne _ _ _ _ (by intro h; cases h)]
    exact copy_has_tilde _ _ _

/-- The same field distinction for COPY route inputs, with source-derived
nonlaunch support kept explicit internally. -/
theorem old_station_copy_route_ne_proof (g : GLab) (hg :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonB g = true)
    (p : Parity) (j : Pass) (mu : Mode) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l) :
    spellG g ≠ Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l := by
  intro eq
  exact old_station_no_tilde g hg (eq ▸ copy_route_has_tilde p j mu l shallow noLaunch)

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.Construction.Passes.Lift.LftCopyGrammar

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Travel.TrvStationOrient (rot)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P blk GoodRoute)

open SourceMembership (actualE)

variable {L' : Type} [DecidableEq L']

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.LftCopyReceiver in
open Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.FOrientCore (OrientedBy) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
theorem solution :
    ∀ (g : GLab) (hg :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonB g = true)
    (p : Parity) (j : Pass) (mu : Mode) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l),
    spellG g ≠ Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l :=
  @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.old_station_copy_route_ne_proof
end
