-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:05:27.965798+00:00
-- url     : https://prove2.me/submissions/5b9bc516-de10-4efa-9272-a2c4a3dc0dd1

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem shallow_of_B {l : LR} (h : shallowB l = true) : Shallow l := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
  case shear =>
    rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first | trivial | exact absurd h (by simp [shallowB, notShearB])
  all_goals first | trivial | exact absurd h (by simp [shallowB])

/-- Every face label of the fixed local route blocks is shallow (fixed blocks, not a stock). -/
theorem allE_shallowB : (allE.all fun en =>
    (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
      match en.t e with | some l => shallowB l | none => true)) = true := by
  decide +kernel

theorem allE_shallow (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ allE)
    (e : Direction 3) (l : LR) (hl : en.t e = some l) : Shallow l := by
  have h1 := List.all_eq_true.mp allE_shallowB en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact shallow_of_B h2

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

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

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

theorem tag_canon (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (s : State) (b : Bool) (l : LL)
    (hl : okL l = true) : CanonB (tag p s b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, tag', CanonB, okL, isCur, privBase]

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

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

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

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

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Passes.Lift.Lft1StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW tag ents dirG Ent LL relabel inLab isPriv dirF FaceF relabelMove)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

theorem face_canon (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
        γ = true := by
  simp only [relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (Tile.Construction.Passes.Delay.SpellFaithful2.ents_okL p b
      (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact Tile.Construction.Passes.Delay.SpellFaithful2.tag_canon p s b l h2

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

end Tile.Construction.Passes.Lift.Lft1StationOrient



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

end Tile.Construction.Travel.TrvComponentOrient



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

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvLabelDir (Char7 NotBr)

theorem north_endsBr (g : NorthPort) : EndsBr (northPortSpell g) :=
  Tile.Construction.Passes.Lift.Lft1StationOrient.northPort_endsBr g

theorem shear_endsBr (x : String) (k : ℕ) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Shear.shearLabel
  apply endsBr_append
  exact endsBr_br

theorem rst_endsBr (p : Parity) (k : RouteKey) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.resetStart
  apply endsBr_append
  exact endsBr_br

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

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ | ⟨g, k, hg⟩ <;> rw [hg]
  · exact north_endsBr g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.guidePort_endsBr p x g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.reset_endsBr p x
  · exact shear_endsBr _ k

end Tile.Construction.Passes.Lift.Lft1LabelDir



end

-- source: Tile.Construction.Passes.Lift.Lft1ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE tagR dirR inLabR spellR)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile face_canon)

open Tile.Construction.Passes.Lift.Lft1RouteOrient (rTile)

open Tile.Construction.Passes.Lift.Lft1LabelDir (RecvL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem keyed_fs (k : RouteKey) (base : String) : FrameSafe
    (Tile.Construction.Passes.Lift.Lft1Route.keyed k base) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.keyed
  cases k <;> exact fs_append _ _ (by decide) (by decide)

theorem last_append (a c : String) (ch : Char) (hc : c.toList.getLast? = some ch) :
    (a ++ c).toList.getLast? = some ch := by
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

/-- A string ending in a one-character string after a non-`F` character is frame-safe. -/
theorem fs_snoc (x y : String) (c d : Char) (hy : y.toList = [d])
    (hx : x.toList.getLast? = some c) (hc : c ≠ 'F') : FrameSafe (x ++ y) := by
  right
  rw [String.toList_append, hy, List.reverse_append]
  show (d :: x.toList.reverse)[1]? ≠ some 'F'
  have h0 : x.toList.reverse[0]? = some c := by
    rw [← hx, ← List.head?_reverse]
    generalize x.toList.reverse = r
    cases r <;> rfl
  rw [List.getElem?_cons_succ, h0]
  intro h
  exact hc (Option.some.inj h)

theorem launch_fs (p : Parity) (k : RouteKey) : FrameSafe
    (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
  cases k
  · exact fs_snoc _ _ '~' 'D' (by decide) (last_append _ _ _ (by decide)) (by decide)
  · exact fs_snoc _ _ '~' 'T' (by decide) (last_append _ _ _ (by decide)) (by decide)

theorem route_fs (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    FrameSafe (spellR p k l) := by
  cases l with
  | resetStart => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.rst_endsBr p k)
  | launch => exact launch_fs p k
  | shear l' n => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_endsBr _ n)
  | missing => exact (hl : False).elim
  | _ => exact keyed_fs k _

theorem recvL_safe : Safe RecvL := by
  rintro L d (⟨γ, hγ, rfl, -⟩ | ⟨p, k, l, hl, rfl, -⟩)
  · exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.station_endsBr γ hγ)
  · exact route_fs p k l hl

end Tile.Construction.Passes.Lift.Lft1ComponentOrient



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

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

open Tile.Construction.Passes.Out.BtermLiftJ (mem_dirs)

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem RouteFace_shallow {l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR} (h : RouteFace l) :
    Tile.Construction.Passes.Lift.SpellFaithful.Shallow l := by
  obtain ⟨en, hen, e, he⟩ := h
  exact Tile.Construction.Passes.Lift.SpellFaithful.allE_shallow en hen e l he

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem modeSpell_safe (mu : Mode) (x : String) :
    FrameSafe (Tile.Construction.Passes.Lift.CopyFamily.modeSpell mu x) := by
  cases mu
  · change FrameSafe (x ++ "~" ++ "D")
    rw [String.append_assoc]
    exact fs_append x "~D" (by decide) (by decide)
  · change FrameSafe (x ++ "~" ++ "T")
    rw [String.append_assoc]
    exact fs_append x "~T" (by decide) (by decide)

theorem copySpell_safe (j : Pass) (mu : Mode) (x : String) :
    FrameSafe (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu x) :=
  modeSpell_safe mu (Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell j x)

theorem nextLaunch_safe (p : Parity) (j : Pass) (mu : Mode) :
    FrameSafe (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · exact modeSpell_safe _ _
  · exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)

theorem copy_spellW_safe (j : Pass) (mu : Mode) (g : LL → String) (l : LL) :
    FrameSafe (spellW (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘ g) l) := by
  cases l with
  | shear l k => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_endsBr _ k)
  | missing =>
      right
      change "<missing-crossing>".toList.reverse[1]? ≠ some 'F'
      decide
  | _ => exact copySpell_safe j mu _

theorem spellG2_safe (j : Pass) (mu : Mode) (gamma : GLab) :
    FrameSafe (spellG2 j mu gamma) := by
  cases gamma with
  | rdr p s l => exact copySpell_safe j mu _
  | prv p s b l => exact copy_spellW_safe j mu _ l

theorem copy_route_spell_safe (p : Parity) (j : Pass) (mu : Mode) (l : LR) :
    FrameSafe (spellWR (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l) := by
  cases l with
  | launch => exact nextLaunch_safe p j mu
  | shear l k => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_endsBr _ k)
  | missing =>
      right
      change "<missing-crossing>".toList.reverse[1]? ≠ some 'F'
      decide
  | _ => exact copySpell_safe j mu _

theorem recvCopy_safe : Safe RecvCopy := by
  rintro L d (⟨p, j, mu, b, gamma, hgamma, rfl, hd⟩ |
    ⟨p, j, mu, l, hl, rfl, hd⟩)
  · exact spellG2_safe j mu gamma
  · exact copy_route_spell_safe p j mu l

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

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

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem liftStation_canon {gamma : GLab} (h : LiftStationFace gamma) :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonB gamma = true := by
  obtain ⟨p,s,b,en,hen,e,he⟩ := h
  exact Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p s b en hen e gamma he

theorem recvLift_old {L : String} {d : Direction 3} (h : RecvLift L d) :
    Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL L d := by
  rcases h with ⟨gamma,hgamma,rfl,rfl⟩ | ⟨p,k,l,hl,rfl,rfl⟩
  · exact Or.inl ⟨gamma,liftStation_canon hgamma,rfl,rfl⟩
  · exact Or.inr ⟨p,k,l,RouteFace_shallow hl,rfl,rfl⟩

theorem recvLft_safe_proof : Safe RecvLft := by
  intro L d h
  rcases h with hl | hc
  · exact Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_safe _ _ (recvLift_old hl)
  · exact recvCopy_safe _ _ hc

end Tile.Construction.Passes.Lift.LftCopyGrammar



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.LftCopyGrammar in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1J (LL) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn) in
open Tile.Construction.Labels.ReplaceChunks (concat render Chunk) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR) in
open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp TBr LoBr) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR) in
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe) in
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1J in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR) in
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe) in
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe) in
open Tile.Construction.Passes.Lift.Lft1Control (State written step) in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1J in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR) in
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe) in
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe) in
theorem solution :
    Safe RecvLft :=
  @Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe_proof
end
