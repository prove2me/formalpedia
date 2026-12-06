-- Prove2me | solution 1 for Tile.Construction.Family.FReceivingCompat.functional
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:44:13.344931+00:00
-- url     : https://prove2.me/submissions/a59bdc38-a568-4c5f-ae86-bc5e1b733bd4

import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
import Theorems.hex_ab.hex_f6.Thm_Tile_Construction_Travel_TrvLabelDir_recvDir_functional
import Theorems.hex_86.hex_4f.Thm_Tile_Construction_Passes_Lift_Lft1ComponentOrient_recvL_fun
import Theorems.hex_50.hex_c3.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_recvTdn_functional
import Theorems.hex_20.hex_ec.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_nodup_all

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.Lift1RouteJBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Route (point prior)

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

end Mirror

section Shear

variable (base : LR → String)

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem find_allE {L : List EntR} (hnd : (L.map inLabR).Nodup) {en : EntR} (hen : en ∈ L) :
    L.find? (fun x => inLabR x == inLabR en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLabR x = inLabR en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_contra hxe
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg some h.symm) hxe
        · exact h
      exact (List.nodup_cons.mp hnd).1 (hx ▸ List.mem_map_of_mem hen')
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLabR h.symm) hx
        · exact h
      exact ih (List.nodup_cons.mp hnd).2 hen'

/-- **The receiving face of every route entry**: the tagged label it receives
has that tagged entry as its unique receiver, on its receiving face. -/
theorem recvR_in (p : Parity) (k : RouteKey) (en : EntR) (hen : en ∈ allE) :
    recvR (tagR p k (inLabR en)) = some (relabel (tagR p k) en.t) ∧
      dirR (tagR p k (inLabR en)) = en.ind := by
  simp only [tagR, recvR, dirR, searchR, find_allE nodup_all hen]
  exact ⟨rfl, rfl⟩

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ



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

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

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

/-- **TRAVEL → TDN, spelled**: the keys `tdn0/1/3` launch the TDN passes
`1, 4, 10` at the opposite parity (`TravelTdnJoint`'s `jOf = ![0,3,9]`,
zero-based). -/
theorem route_launch_tdn (p : Parity) :
    nextLaunch p .tdn0 = tdnLaunch p.flip 1 ∧ nextLaunch p .tdn1 = tdnLaunch p.flip 4 ∧
      nextLaunch p .tdn3 = tdnLaunch p.flip 10 := ⟨rfl, rfl, rfl⟩

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Native.KeyParams (keySourceCell)

/-- **The TRAVEL launch label is the TDN launch label**, every pass. -/
theorem tdnLaunch_eq_lo (q : Tile.Construction.Travel.J.Parity) (j : Pass) :
    Tile.Construction.Travel.TrvRoute.tdnLaunch q (j.val + 1) =
        Tile.Construction.Passes.Tdn.Core.lo j (parB q) 3 := by
  cases q <;> fin_cases j <;> decide

/-- **TRAVEL → TDN, labels**: the three TDN keys of a TRAVEL route launch the
structural TDN passes 1, 4, 10 (index `0, 3, 9`) at the opposite parity, with
exactly the spelled `zm` input of the first station's reader LU. -/
theorem trv_tdn_launch_struct (q : Tile.Construction.Travel.J.Parity) :
    Tile.Construction.Travel.TrvRoute.nextLaunch q .tdn0 =
        spellG (.rdr 0 (parB q.flip) (.lo false 3)) ∧
    Tile.Construction.Travel.TrvRoute.nextLaunch q .tdn1 =
        spellG (.rdr 3 (parB q.flip) (.lo false 3)) ∧
    Tile.Construction.Travel.TrvRoute.nextLaunch q .tdn3 =
        spellG (.rdr 9 (parB q.flip) (.lo false 3)) := by
  obtain ⟨h0, h1, h3⟩ := Tile.Construction.Travel.J.route_launch_tdn q
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; exact tdnLaunch_eq_lo q.flip 0
  · rw [h1]; exact tdnLaunch_eq_lo q.flip 3
  · rw [h3]; exact tdnLaunch_eq_lo q.flip 9

end Tile.Construction.Passes.Tdn.StructJ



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

/-- The twelve heads are pairwise incomparable (66 literal prefix checks). -/
theorem tagsT_pairwise : tagsT.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeT_lt {l : LR} (hl : Shallow l) : codeT l < tagsT.length := by
  cases l <;> first | exact absurd hl id | (dsimp only [codeT, tagsT]; decide)

/-- **Every shallow TDN spelling starts with the head of its constructor.** -/
theorem spellT_tag (j : Pass) (p : Bool) (l : LR) (hl : Shallow l) :
    ∃ r, (spellT j p l).toList = tagsT[codeT l]'(codeT_lt hl) ++ r := by
  cases l <;> first
    | exact absurd hl id
    | (dsimp only [spellT, tagsT, codeT, Tile.Construction.Passes.Tdn.Core.resetStart,
        Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
        Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
        Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
        Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
        Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
        Tile.Construction.Passes.Tdn.Route.keyed, Tile.Construction.Passes.Tdn.Core.shearSpelling,
        Tile.Construction.Passes.Tdn.Core.nextLaunch, Tile.Construction.Passes.Tdn.Core.lo,
        Tile.Construction.Passes.Tdn.Core.q6serLaunch, Tile.Construction.Passes.Tdn.Core.northBase,
        intercalate1, intercalate2, intercalate3, intercalate4]
       (try split) <;> simp <;> exact ⟨_, rfl⟩)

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

theorem name_head (x : State) : ∃ rest,
    (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName x).toList =
      'L' :: 'F' :: 'T' :: '1' :: '.' :: rest := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  rcases stateName x with i | _ | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

theorem trv_name_head (x : State) : ∃ rest,
    (Tile.Construction.Travel.TrvControl.sourceStateName x).toList =
      'T' :: 'R' :: 'V' :: '.' :: rest := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rcases stateName x with i | m | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · cases m <;> exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

theorem trv_keyName_head (k : Tile.Construction.Travel.TrvKey.Key) : ∃ rest,
    (Tile.Construction.Travel.TrvKey.keyName k).toList = 'T' :: 'R' :: 'V' :: rest := by
  cases k <;> exact ⟨_, by simp [Tile.Construction.Travel.TrvKey.keyName]; exact rfl⟩

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

theorem intercalate5 (s a b c d e : String) :
    String.intercalate s [a, b, c, d, e] = a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e := rfl

theorem intercalate6 (s a b c d e f : String) :
    String.intercalate s [a, b, c, d, e, f] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f := rfl

theorem intercalate7 (s a b c d e f g : String) :
    String.intercalate s [a, b, c, d, e, f, g] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f ++ s ++ g := rfl

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

/-- The twenty-one heads are pairwise incomparable (210 literal prefix checks). -/
theorem tagsN_pairwise : tagsN.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeL_lt (l : LL) : codeL l < tagsN.length := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [codeL, tagsN]; decide)

theorem codeG_lt (a : GLab) : codeG a < tagsN.length := by
  cases a <;> exact codeL_lt _

/-- **Every local spelling starts with the head of its constructor** (any label, any context;
the shear and `missing` spellings included). -/
theorem spellN_head (j : Pass) (p b : Bool) (l : LL) :
    ∃ r, (spellN j p b l).toList = tagsN[codeL l]'(codeL_lt l) ++ r := by
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  (dsimp only [spellN, spellBase, tagsN, codeL,
     Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
     Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
     Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
     Tile.Construction.Passes.Tdn.Core.shearSpelling,
     Tile.Construction.Passes.Tdn.Station.localLab,
         Tile.Construction.Passes.Tdn.Station.transitionLab,
     Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
     Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab]
   simp) <;> exact ⟨_, rfl⟩

/-- **Every station spelling starts with the head of its constructor.** -/
theorem spellG_head (a : GLab) : ∃ r, (spellG a).toList = tagsN[codeG a]'(codeG_lt a) ++ r := by
  cases a <;> exact spellN_head _ _ _ _

/-- A canonical non-shear label has the shape of its code. -/
theorem shp_of_code (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : Shp (codeG a) a := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL]
     first
     | exact ⟨_, _, rfl⟩
     | exact ⟨_, _, _, rfl⟩
     | exact ⟨_, _, _, _, rfl⟩
     | exact ⟨_, _, _, _, _, rfl⟩)

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

open Tile.Construction.Native.KeyParams (frameTile)

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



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

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

theorem char7_eq {c c' : Char} {L : String} (h : Char7 c L) (h' : Char7 c' L) : c = c' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  rw [hr] at hr'
  simp only [List.cons.injEq] at hr'
  exact hr'.2.2.2.2.2.2.2.1

theorem northPort_c7 (g : NorthPort) : Char7 'n' (northPortSpell g) := by
  cases g <;>
    (dsimp only [Char7, northPortSpell, northBase]) <;> simp []

theorem guidePort_c7 (p : Parity) (q : State) (g : GuidePort) :
    Char7 'g' (guidePortSpell p q g) ∨ Char7 'e' (guidePortSpell p q g) := by
  cases g
  · left; dsimp only [Char7, guidePortSpell]; simp []
  · right; dsimp only [Char7, guidePortSpell]; simp []
  · left; dsimp only [Char7, guidePortSpell]; simp []

theorem rst_c7 (p : Parity) (k : Key) : Char7 'r' (Tile.Construction.Travel.TrvRoute.resetStart p
    k) := by
  dsimp only [Char7, Tile.Construction.Travel.TrvRoute.resetStart]; simp []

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

theorem modeD_notBr : NotBr "D" ∧ ("D" : String).toList ≠ [] := ⟨by unfold NotBr; decide, by decide⟩

theorem modeT_notBr : NotBr "T" ∧ ("T" : String).toList ≠ [] := ⟨by unfold NotBr; decide, by decide⟩

theorem tildeD_notBr : NotBr "~D" ∧ ("~D" : String).toList ≠ [] :=
    ⟨by unfold NotBr; decide, by decide⟩

theorem tildeT_notBr : NotBr "~T" ∧ ("~T" : String).toList ≠ [] :=
    ⟨by unfold NotBr; decide, by decide⟩

theorem delayLaunch_notBr (p : Parity) (μ : Tile.Construction.Travel.TrvKey.Mode) :
    NotBr (Tile.Construction.Travel.TrvRoute.delayLaunch p μ) := by
  cases μ
  · unfold Tile.Construction.Travel.TrvRoute.delayLaunch
      Tile.Construction.Passes.Delay.NorthSpelling.spell
    apply notBr_append
    · exact modeD_notBr.1
    · exact modeD_notBr.2
  · unfold Tile.Construction.Travel.TrvRoute.delayLaunch
      Tile.Construction.Passes.Delay.NorthSpelling.spell
    apply notBr_append
    · exact modeT_notBr.1
    · exact modeT_notBr.2

theorem tdmLaunch_notBr (p : Parity) (μ : Tile.Construction.Travel.TrvKey.Mode) :
    NotBr (Tile.Construction.Travel.TrvRoute.tdmLaunch p μ) := by
  cases μ
  · unfold Tile.Construction.Travel.TrvRoute.tdmLaunch Tile.Construction.Passes.Tdm.North.lo
      Tile.Construction.Passes.Tdm.North.localLab
      Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.Core.modeSpell
    apply notBr_append
    · exact tildeD_notBr.1
    · exact tildeD_notBr.2
  · unfold Tile.Construction.Travel.TrvRoute.tdmLaunch Tile.Construction.Passes.Tdm.North.lo
      Tile.Construction.Passes.Tdm.North.localLab
      Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.Core.modeSpell
    apply notBr_append
    · exact tildeT_notBr.1
    · exact tildeT_notBr.2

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

end Tile.Construction.Travel.TrvLabelDir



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

open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq NotBr notBr_append not_endsBr_notBr)

theorem north_c7 (g : NorthPort) : Char7 'n' (northPortSpell g) := by
  cases g <;> (dsimp only [Char7, northPortSpell, northBase]) <;> simp []

theorem guide_c7 (p : Parity) (q : State) (g : GuidePort) :
    Char7 'g' (guidePortSpell p q g) ∨ Char7 'e' (guidePortSpell p q g) := by
  cases g
  · left; dsimp only [Char7, guidePortSpell]; simp []
  · right; dsimp only [Char7, guidePortSpell]; simp []
  · left; dsimp only [Char7, guidePortSpell]; simp []

theorem reset_c7 (p : Parity) (q : State) : Char7 'r' (resetStartSpell p q) := by
  dsimp only [Char7, resetStartSpell]; simp []

theorem shear_c7 (x : String) (k : ℕ) :
    Char7 's' (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  dsimp only [Char7, Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]; simp []

theorem north_endsBr (g : NorthPort) : EndsBr (northPortSpell g) :=
  Tile.Construction.Passes.Lift.Lft1StationOrient.northPort_endsBr g

theorem shear_endsBr (x : String) (k : ℕ) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Shear.shearLabel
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

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem trv_functional : Functional Tile.Construction.Travel.TrvLabelDir.RecvDir :=
  fun _ _ _ h h' => Tile.Construction.Travel.TrvLabelDir.recvDir_functional h h'

end Tile.Construction.Family.FOrientCore



end

-- source: Tile.Construction.Passes.Tdn.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL codeG_lt spellG_head tagsN_pairwise shp_of_code Shp shearN_form CanonN NSN)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT sep_of_pairwise)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Passes.Tdn.StationOrient (RecvN)

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR inLab_shallow)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem code_of_head {γ : GLab} {k : ℕ} (hk : k < tagsN.length) {r : List Char}
    (h : (spellG γ).toList = tagsN[k]'hk ++ r) : codeG γ = k := by
  obtain ⟨r0, hr0⟩ := spellG_head γ
  exact sep_of_pairwise tagsN_pairwise (codeG_lt γ) hk (hr0.symm.trans h)

theorem nsn_of_code {γ : GLab} (hγ : CanonN γ = true) (hc : codeG γ ≠ 19) : NSN γ = true := by
  cases hs : NSN γ
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    exact absurd rfl hc
  · rfl

theorem rst_ind : ∀ en ∈ allE, inLabR en = .resetStart → en.ind = ym := by decide +kernel

theorem spellN_endsBr (j : Pass) (p b : Bool) (l : LL) (hl : l ≠ .missing) :
    EndsBr (spellN j p b l) := by
  cases l with
  | missing => exact absurd rfl hl
  | shear l k =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.Core.shearSpelling]
    apply endsBr_append; exact endsBr_br
  | guide g =>
    cases g <;>
    · dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.guideIn,
        Tile.Construction.Passes.Tdn.Core.guideEdge, Tile.Construction.Passes.Tdn.Core.guideFork]
      apply endsBr_append; exact endsBr_br
  | reset =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.resetStart]
    apply endsBr_append; exact endsBr_br
  | bridge k o =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Station.bridgeLab]
    apply endsBr_append; exact endsBr_brbr
  | _ =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.lo,
      Tile.Construction.Passes.Tdn.Core.northBase, Tile.Construction.Passes.Tdn.Station.localLab,
      Tile.Construction.Passes.Tdn.Station.transitionLab, Tile.Construction.Passes.Tdn.Station.sa,
      Tile.Construction.Passes.Tdn.Station.baseLab]
    apply endsBr_append; exact endsBr_brbr

theorem station_endsBr (γ : GLab) (hγ : CanonN γ = true) : EndsBr (spellG γ) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · by_cases hm : l = .missing
    · subst hm; exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellN_endsBr j p false l hm
  · by_cases hm : l = .missing
    · subst hm; exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellN_endsBr j p b l hm

end Tile.Construction.Passes.Tdn.ComponentOrient



end

-- source: Tile.Construction.Family.FReceivingCompat
section

set_option autoImplicit false

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

theorem lft_name_hasL (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s).toList := by
  obtain ⟨rest, h⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.name_head s
  rw [h]
  simp

theorem lft_north_hasL (g : Tile.Construction.Passes.Lift.Lft1Spelling.NorthPort) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g).toList := by
  cases g <;>
    (dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple,
          Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_guide_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell p s g).toList := by
  cases g <;> (dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_shear_hasL (x : String) (n : Nat) (hx : 'L' ∈ x.toList) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x n).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp [String.toList_append, hx]

theorem lft_station_marker (γ : Tile.Construction.Passes.Lift.Lift1J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ = true) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1J.spellG γ).toList ∨
      (Tile.Construction.Passes.Lift.Lift1J.dirG γ = ym ∧ ∃ p s,
        Tile.Construction.Passes.Lift.Lift1J.spellG γ =
            Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s) := by
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class γ hγ with
      ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, p, s, hg⟩ | ⟨g, n, hg⟩
  · left; rw [hg]; exact lft_north_hasL g
  · left; rw [hg]; exact lft_guide_hasL p s g
  · exact Or.inr ⟨hd, p, s, hg⟩
  · left; rw [hg]; exact lft_shear_hasL _ n (lft_north_hasL g)

theorem lft_key_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k).toList := by
  cases k <;> decide

theorem lft_keyed_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (base : String) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.keyed k base).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.keyed]
  simp [String.toList_append, lft_key_hasL]

theorem lft_base_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | resetStart =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.resetStart]
    simp [String.toList_append, lft_key_hasL]
  | launch =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
    simp [String.toList_append]
  | shear l n => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | _ => exact lft_keyed_hasL k _

theorem lft_route_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | shear l n => exact lft_shear_hasL _ n (lft_base_hasL p k l hl)
  | missing => exact (hl : False).elim
  | _ => exact lft_base_hasL p k _ hl

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

theorem avoidsLV_append (s t : String) :
    AvoidsLV (s ++ t) ↔ AvoidsLV s ∧ AvoidsLV t := by
  simp only [AvoidsLV, String.toList_append, List.mem_append, not_or]
  constructor
  · rintro ⟨⟨hLs, hLt⟩, ⟨hVs, hVt⟩⟩
    exact ⟨⟨hLs, hVs⟩, ⟨hLt, hVt⟩⟩
  · rintro ⟨⟨hLs, hVs⟩, ⟨hLt, hVt⟩⟩
    exact ⟨⟨hLs, hLt⟩, ⟨hVs, hVt⟩⟩

theorem nat_avoidsLV (n : Nat) : AvoidsLV (toString n) := by
  constructor
  · intro h
    have hh := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' (by simpa using h)
    simp at hh
  · intro h
    have hh := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'V' (by simpa using h)
    simp at hh

theorem tdn_par_avoids (p : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.parityName p) := by
  cases p <;> decide

theorem tdn_bit_avoids (b : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.bitName b) := by
  cases b <;> decide

theorem tdn_pass_avoids (j : Pass) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.passName j) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.passName]
  simp only [avoidsLV_append, nat_avoidsLV, and_true]
  decide

theorem tdn_state_avoids (j : Pass) (p : Bool) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.stateName j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.stateName]
  simp only [avoidsLV_append, tdn_par_avoids, tdn_pass_avoids, true_and, and_true]
  decide

theorem tdn_key_avoids (j : Pass) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.keyName j) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.keyName]
  split
  · simp only [avoidsLV_append, nat_avoidsLV, and_true]
    decide
  · decide

theorem store_edge_avoids (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    AvoidsLV (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e) := by
  cases e <;> decide

theorem inout_avoids (b : Bool) :
    AvoidsLV (if b then "out" else "in") := by
  cases b <;> decide

theorem first_middle_avoids (b : Bool) :
    AvoidsLV (if b then "first" else "middle") := by
  cases b <;> decide

theorem tdn_lo_avoids (j : Pass) (p : Bool) (n : Nat) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.lo j p n) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase]
  simp only [avoidsLV_append, tdn_par_avoids, tdn_state_avoids, nat_avoidsLV,
    true_and, and_true]
  decide

theorem tdn_q6_avoids (p : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.q6serLaunch p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
      Tile.Construction.Passes.Tdn.Core.northBase]
  simp only [avoidsLV_append, tdn_par_avoids, true_and, and_true]
  decide

theorem tdn_next_avoids (j : Pass) (p : Bool) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.nextLaunch]
  split
  · exact tdn_lo_avoids _ _ _
  · exact tdn_q6_avoids _

theorem tdn_base_avoids (j : Pass) (p b : Bool) (l : LL) :
    AvoidsLV (Tile.Construction.Passes.Tdn.StructJ.spellBase j p b l) := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellBase,
        Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
      Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
          Tile.Construction.Passes.Tdn.Core.guideFork,
      Tile.Construction.Passes.Tdn.Core.resetStart, Tile.Construction.Passes.Tdn.Station.localLab,
      Tile.Construction.Passes.Tdn.Station.transitionLab,
          Tile.Construction.Passes.Tdn.Station.transitionFields,
      Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
      Tile.Construction.Passes.Tdn.Station.baseLab,
          Tile.Construction.Passes.Tdn.Station.rawLab]) <;>
    (try simp only [List.cons_append, List.nil_append,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      Tile.Construction.Probe.SpellFaithful3.intercalate5,
          Tile.Construction.Probe.SpellFaithful3.intercalate6,
      Tile.Construction.Probe.SpellFaithful3.intercalate7, avoidsLV_append,
      tdn_par_avoids, tdn_state_avoids, tdn_pass_avoids, tdn_key_avoids,
      tdn_bit_avoids, nat_avoidsLV, store_edge_avoids, inout_avoids,
      true_and, and_true]) <;>
    decide

theorem tdn_spellN_avoids (j : Pass) (p b : Bool) (l : LL) :
    AvoidsLV (Tile.Construction.Passes.Tdn.StructJ.spellN j p b l) := by
  induction l with
  | shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    simp only [avoidsLV_append, ih, nat_avoidsLV, true_and, and_true]
    decide
  | missing => change AvoidsLV "<missing-crossing>"; decide
  | _ => exact tdn_base_avoids j p b _

theorem tdn_spellT_avoids (j : Pass) (p : Bool) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) :
    AvoidsLV (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l) := by
  induction l with
  | shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    simp only [avoidsLV_append, ih, nat_avoidsLV, true_and, and_true]
    decide
  | launch => exact tdn_next_avoids j p
  | missing => change AvoidsLV "<missing-crossing>"; decide
  | _ =>
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.resetStart,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed]
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      avoidsLV_append, tdn_par_avoids, tdn_key_avoids, nat_avoidsLV,
      first_middle_avoids, true_and, and_true]
    decide

theorem recvTdn_avoids {L : String} {d : Direction 3}
    (h : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d) : AvoidsLV L := by
  rcases h with ⟨γ, hγ, rfl, hd⟩ | ⟨j, p, en, hen, rfl, hd⟩
  · cases γ <;> exact tdn_spellN_avoids _ _ _ _
  · exact tdn_spellT_avoids _ _ _

theorem tdn_reset_head {L : String} {d : Direction 3}
    (h : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d)
    (hhead : ∃ rest, L.toList = "c43-r1-reset-start[".toList ++ rest) :
    d = ym := by
  rcases h with ⟨γ, hγ, rfl, rfl⟩ | ⟨j, p, en, hen, rfl, rfl⟩
  · obtain ⟨rest, hr⟩ := hhead
    have hc : Tile.Construction.Probe.SpellFaithful3.codeG γ = 18 :=
      Tile.Construction.Passes.Tdn.ComponentOrient.code_of_head (k := 18) (by decide) hr
    have hs : Tile.Construction.Probe.SpellFaithful3.NSN γ = true :=
      Tile.Construction.Passes.Tdn.ComponentOrient.nsn_of_code hγ (by omega)
    have hsh : Tile.Construction.Probe.SpellFaithful3.Shp 18 γ :=
      hc ▸ Tile.Construction.Probe.SpellFaithful3.shp_of_code γ hγ hs
    obtain ⟨j, p, rfl⟩ := hsh
    rfl
  · obtain ⟨rest, hr⟩ := hhead
    have hs := Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en hen
    obtain ⟨r, hr0⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.spellT_tag j p
        (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) hs
    have hc : Tile.Construction.Passes.Delay.SpellFaithful2.codeT
        (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) = 0 :=
      Tile.Construction.Passes.Delay.SpellFaithful2.sep_of_pairwise
          Tile.Construction.Passes.Delay.SpellFaithful2.tagsT_pairwise
        (Tile.Construction.Passes.Delay.SpellFaithful2.codeT_lt hs) (j := 0) (by decide)
            (hr0.symm.trans hr)
    have hl : Tile.Construction.Passes.Tdn.RouteJ.inLabR en = .resetStart := by
      cases hli : Tile.Construction.Passes.Tdn.RouteJ.inLabR en <;>
        simp only [hli, Tile.Construction.Passes.Delay.SpellFaithful2.codeT] at hc <;>
        first | rfl | omega
    exact Tile.Construction.Passes.Tdn.ComponentOrient.rst_ind en hen hl

theorem lft_tdn_compatible {L : String} {d d' : Direction 3}
    (hl : Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL L d)
    (hn : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d') : d = d' := by
  have hav := (recvTdn_avoids hn).1
  rcases hl with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, l, hsh, rfl, rfl⟩
  · rcases lft_station_marker γ hγ with hL | ⟨hd, p, s, hreset⟩
    · exact (hav hL).elim
    · have hn' : d' = ym := tdn_reset_head hn (by
        rw [hreset]
        refine ⟨(Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p).toList ++ ",".toList ++
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s).toList ++ "]".toList, ?_⟩
        dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell]
        simp only [String.toList_append, List.append_assoc])
      exact hd.trans hn'.symm
  · exact (hav (lft_route_hasL p k l hsh)).elim

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

theorem trv_nat_noL (n : Nat) : 'L' ∉ (toString n).toList := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' (by simpa using h)
  simp at hd

theorem trv_digits_noL (n : Nat) : 'L' ∉ Nat.toDigits 10 n := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' h
  simp at hd

theorem trv_parity_noL (p : Tile.Construction.Passes.Delay.Control.Parity) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.paritySpell p).toList := by
  cases p <;> decide

theorem trv_bit_noL (b : Bool) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.bitSpell b).toList := by
  cases b <;> decide

theorem trv_store_noL (e : Tile.Construction.Travel.TrvSpelling.StoreEdge) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell e).toList := by
  cases e <;> decide

theorem trv_key_noL (k : Tile.Construction.Travel.TrvKey.Key) :
    'L' ∉ (Tile.Construction.Travel.TrvKey.keyName k).toList := by
  cases k <;> decide

theorem trv_name_noL (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvControl.sourceStateName s).toList := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rcases Tile.Construction.Travel.TrvControl.stateName s with n | μ | k
  · simp [Tile.Construction.Travel.TrvControl.renderStateName, String.toList_append,
      trv_nat_noL, trv_digits_noL]
  · have header : 'L' ∉ (Tile.Construction.Travel.TrvControl.renderStateName
      (.header μ)).toList := by
      cases μ <;> decide
    exact header
  · cases k with
    | live k =>
      simp [Tile.Construction.Travel.TrvControl.renderStateName,
          Tile.Construction.Travel.TrvControl.renderFinalKey,
        String.toList_append, trv_key_noL]
    | dormantBad =>
      have bad : 'L' ∉ (Tile.Construction.Travel.TrvControl.renderStateName
          (.final .dormantBad)).toList := by
        decide
      exact bad

theorem noL_not_mem {s : String} (h : NoL s) : 'L' ∉ s.toList := h

theorem noL_append {s t : String} (hs : NoL s) (ht : NoL t) : NoL (s ++ t) := by
  simpa only [NoL, String.toList_append, List.mem_append, not_or] using And.intro hs ht

theorem noL_ite (P : Prop) [Decidable P] {s t : String} (hs : NoL s) (ht : NoL t) :
    NoL (if P then s else t) := by split <;> assumption

theorem noL_name (s : Tile.Construction.Travel.TrvControl.State) :
    NoL (Tile.Construction.Travel.TrvControl.sourceStateName s) := trv_name_noL s

theorem noL_parity (p : Tile.Construction.Passes.Delay.Control.Parity) :
    NoL (Tile.Construction.Travel.TrvSpelling.paritySpell p) := trv_parity_noL p

theorem noL_bit (b : Bool) : NoL (Tile.Construction.Travel.TrvSpelling.bitSpell b) :=
    trv_bit_noL b

theorem noL_store (e : Tile.Construction.Travel.TrvSpelling.StoreEdge) :
    NoL (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell e) := trv_store_noL e

theorem noL_nat (n : Nat) : NoL (toString n) := trv_nat_noL n

theorem noL_key (k : Tile.Construction.Travel.TrvKey.Key) :
    NoL (Tile.Construction.Travel.TrvKey.keyName k) := trv_key_noL k

attribute [local irreducible] NoL

theorem noL_scoped (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    NoL (Tile.Construction.Travel.TrvSpelling.sourceStateName p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
          first
              | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
              | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
              | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))

theorem noL_tuple (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    NoL (Tile.Construction.Travel.TrvSpelling.transitionTuple tr) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple,
      Tile.Construction.Travel.TrvSpelling.sourceStateName]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
          first
              | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
              | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
              | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))

theorem noL_northBase (s : String) (hs : NoL s) :
    NoL (Tile.Construction.Travel.TrvSpelling.northBase s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northBase]
  repeat' first | exact hs | ((
                                 first
                                     | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                                     | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                                     | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                                           first
                                               | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                                               | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                                               | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))

theorem trv_north_noL (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.northPortSpell g).toList := by
  apply noL_not_mem
  cases g
  case bridge tr n out =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
            first
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                      first
                          | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                          | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                          | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))
  all_goals
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    apply noL_northBase
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
            first
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                      first
                          | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                          | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                          | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))

theorem trv_guide_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g).toList := by
  apply noL_not_mem
  cases g <;> dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;> ((
                                                                                       repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                                                                                           first
                                                                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                                                                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                                                                                               | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                                                                                                     first
                                                                                                         | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                                                                                                         | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                                                                                                         | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))

theorem trv_resetToken_noL (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s).toList := by
  unfold Tile.Construction.Travel.TrvSpelling.resetTokenSpell
  cases h : Tile.Construction.Travel.TrvControl.finalKey s with
  | none => simp [String.toList_append, trv_name_noL]
  | some k =>
    cases k with
    | live k => exact trv_key_noL k
    | dormantBad => change 'L' ∉ ("dormant-bad" : String).toList; decide

theorem trv_reset_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.resetStartSpell p s).toList := by
  have hs : NoL (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s) := by
    unfold NoL
    exact trv_resetToken_noL s
  apply noL_not_mem
  dsimp only [Tile.Construction.Travel.TrvSpelling.resetStartSpell]
  repeat' first | exact hs | ((
                                 first
                                     | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                                     | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                                     | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                                           first
                                               | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                                               | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                                               | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))

theorem trv_station_noL (γ : Tile.Construction.Travel.J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ = true) :
    'L' ∉ (Tile.Construction.Travel.J.spellG γ).toList := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨_, p, s, hg⟩ <;> rw [hg]
  · exact trv_north_noL g
  · exact trv_guide_noL p s g
  · exact trv_reset_noL p s

theorem trv_routeReset_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) :
    'L' ∉ (Tile.Construction.Travel.TrvRoute.resetStart p k).toList := by
  apply noL_not_mem
  dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
          first
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
              | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                    first
                        | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                        | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                        | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))

theorem trv_port_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (pi : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : pi ≠ .launch) : 'L' ∉ (Tile.Construction.Travel.J.portSpell p k pi).toList := by
  apply noL_not_mem
  cases pi <;> (try cases ‹Tile.Construction.Family.SelectKeyedRoute.Phase›) <;>
    (try exact (hp rfl).elim) <;>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.tailEdge,
          Tile.Construction.Travel.TrvRoute.tailFork,
      Tile.Construction.Travel.TrvRoute.lowerStart, Tile.Construction.Travel.TrvRoute.lowerEdge,
      Tile.Construction.Travel.TrvRoute.westIn, Tile.Construction.Travel.TrvRoute.westEdge,
      Tile.Construction.Travel.TrvRoute.westArrive, Tile.Construction.Travel.TrvRoute.upperStart,
      Tile.Construction.Travel.TrvRoute.headEdge, Tile.Construction.Travel.TrvRoute.routeLabel,
          Tile.Construction.Travel.TrvRoute.keyed]
  all_goals
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
            first
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                      first
                          | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                          | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                          | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))

theorem trv_tdnLaunch_noL (p : Tile.Construction.Passes.Delay.Control.Parity) (n : Nat) :
    'L' ∉ (Tile.Construction.Travel.TrvRoute.tdnLaunch p n).toList := by
  apply noL_not_mem
  dsimp only [Tile.Construction.Travel.TrvRoute.tdnLaunch]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
          first
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
              | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                    first
                        | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                        | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                        | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))

theorem trv_launch_Br_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (h : EndsBr
        (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) :
    'L' ∉ (Tile.Construction.Travel.TrvRoute.nextLaunch p k).toList := by
  cases k with
  | contD => exact trv_north_noL (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3)
  | contT => exact trv_north_noL (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3)
  | nextD => exact trv_north_noL (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3)
  | nextT => exact trv_north_noL (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3)
  | delayD => exact (Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr h
      (Tile.Construction.Travel.TrvLabelDir.delayLaunch_notBr p.flip .D)).elim
  | delayT => exact (Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr h
      (Tile.Construction.Travel.TrvLabelDir.delayLaunch_notBr p.flip .T)).elim
  | tdmD => exact (Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr h
      (Tile.Construction.Travel.TrvLabelDir.tdmLaunch_notBr p.flip .D)).elim
  | tdmT => exact (Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr h
      (Tile.Construction.Travel.TrvLabelDir.tdmLaunch_notBr p.flip .T)).elim
  | tdn0 => exact trv_tdnLaunch_noL p.flip 1
  | tdn1 => exact trv_tdnLaunch_noL p.flip 4
  | tdn3 => exact trv_tdnLaunch_noL p.flip 10

theorem trv_station_r (γ : Tile.Construction.Travel.J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ = true)
    (hr : Char7 'r' (Tile.Construction.Travel.J.spellG γ)) : Tile.Construction.Travel.J.dirG γ =
        ym := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, _⟩
  · rw [hg] at hr
    exact absurd (char7_eq (Tile.Construction.Travel.TrvLabelDir.northPort_c7 g) hr) (by decide)
  · rw [hg] at hr
    rcases Tile.Construction.Travel.TrvLabelDir.guidePort_c7 p s g with hg | hg <;>
      exact absurd (char7_eq hg hr) (by decide)
  · exact hd

theorem lft_station_r (γ : Tile.Construction.Passes.Lift.Lift1J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ = true)
    (hr : Char7 'r' (Tile.Construction.Passes.Lift.Lift1J.spellG γ)) :
        Tile.Construction.Passes.Lift.Lift1J.dirG γ = ym := by
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, _⟩ | ⟨g, n, hg⟩
  · rw [hg] at hr
    exact absurd (char7_eq (Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 g) hr) (by decide)
  · rw [hg] at hr
    rcases Tile.Construction.Passes.Lift.Lft1LabelDir.guide_c7 p s g with hg | hg <;>
      exact absurd (char7_eq hg hr) (by decide)
  · exact hd
  · rw [hg] at hr
    exact absurd (char7_eq (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7 _ n) hr) (by decide)

/-- The north class of any raw LIFT route label is exactly launch. -/
theorem lft_route_north_launch (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
        (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (hn : Char7 'n' (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l)) : l = .launch := by
  cases l with
  | launch => rfl
  | shear l n =>
    exact absurd (char7_eq (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7
        (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l) n) hn)
      (by decide)
  | _ =>
    obtain ⟨rest, hn⟩ := hn
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR,
      Tile.Construction.Passes.Lift.Lift1RouteJ.baseR,
          Tile.Construction.Passes.Lift.Lft1Route.resetStart,
      Tile.Construction.Passes.Lift.Lft1Route.tailEdge,
          Tile.Construction.Passes.Lift.Lft1Route.tailFork,
      Tile.Construction.Passes.Lift.Lft1Route.lowerStart,
          Tile.Construction.Passes.Lift.Lft1Route.lowerEdge,
      Tile.Construction.Passes.Lift.Lft1Route.westIn,
          Tile.Construction.Passes.Lift.Lft1Route.westEdge,
      Tile.Construction.Passes.Lift.Lft1Route.westArrive,
          Tile.Construction.Passes.Lift.Lft1Route.upperStart,
      Tile.Construction.Passes.Lift.Lft1Route.headEdge,
          Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
      Tile.Construction.Passes.Lift.Lft1Route.keyed] at hn
    simp at hn

theorem lft_launch_dir (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.dirR (p, k, .launch) = zm := by
  simpa [Tile.Construction.Passes.Lift.Lift1RouteJ.tagR,
      Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR,
    Tile.Construction.Passes.Lift.Lift1RouteJ.luE,
        Tile.Construction.Passes.Lift.Lift1RouteJ.luTileR] using
    (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p k
        Tile.Construction.Passes.Lift.Lift1RouteJ.luE
        Tile.Construction.Passes.Lift.Lift1RouteJ.luE_mem).2

theorem trv_port_lft_station_ne (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (π : Tile.Construction.Family.SelectKeyedRoute.Port)
    (γ : Tile.Construction.Passes.Lift.Lift1J.GLab) (hγ :
        Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ = true) :
    Tile.Construction.Travel.J.portSpell p k π ≠ Tile.Construction.Passes.Lift.Lift1J.spellG γ := by
  intro he
  have hb : EndsBr (Tile.Construction.Travel.J.portSpell p k π) := by
    rw [he]
    exact Tile.Construction.Passes.Lift.Lft1LabelDir.station_endsBr γ hγ
  by_cases hπ : π = .launch
  · subst π
    change Tile.Construction.Travel.TrvRoute.nextLaunch p k =
        Tile.Construction.Passes.Lift.Lift1J.spellG γ at he
    have hnL : 'L' ∉ (Tile.Construction.Passes.Lift.Lift1J.spellG γ).toList := by
      rw [← he]
      exact trv_launch_Br_noL p k hb
    rcases lft_station_marker γ hγ with hL | ⟨_, q, s, hs⟩
    · exact hnL hL
    · have hr := Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 q s
      rw [← hs, ← he] at hr
      exact absurd (char7_eq (Tile.Construction.Travel.TrvLabelDir.launch_c7 p k) hr) (by decide)
  · exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr hb
      (Tile.Construction.Travel.TrvLabelDir.port_notBr p k π hπ)

theorem trv_lft_compatible {L : String} {d d' : Direction 3}
    (ht : Tile.Construction.Travel.TrvLabelDir.RecvDir L d)
    (hl : Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL L d') : d = d' := by
  rcases ht with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, π, rfl, rfl⟩ | ⟨p, k, rfl, rfl⟩ <;>
  rcases hl with ⟨γ', hγ', he, rfl⟩ | ⟨q, c, l, hsh, he, rfl⟩
  · rcases lft_station_marker γ' hγ' with hL | ⟨hd, p', s, hs⟩
    · exact (trv_station_noL γ hγ (he ▸ hL)).elim
    · have hr := Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 p' s
      rw [← hs, he] at hr
      exact (trv_station_r γ hγ hr).trans hd.symm
  · exact (trv_station_noL γ hγ (he ▸ lft_route_hasL q c l hsh)).elim
  · exact (trv_port_lft_station_ne p k π γ' hγ' he.symm).elim
  · by_cases hπ : π = .launch
    · subst π
      have hn : Char7 'n' (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR q c l) := by
        rw [he]
        exact Tile.Construction.Travel.TrvLabelDir.launch_c7 p k
      have hll := lft_route_north_launch q c l hn
      subst l
      exact (lft_launch_dir q c).symm
    · exact (trv_port_noL p k π hπ (he ▸ lft_route_hasL q c l hsh)).elim
  · have hr : Char7 'r' (Tile.Construction.Passes.Lift.Lift1J.spellG γ') := by
      rw [he]
      exact Tile.Construction.Travel.TrvLabelDir.rst_c7 p k
    exact (lft_station_r γ' hγ' hr).symm
  · exact (trv_routeReset_noL p k (he ▸ lft_route_hasL q c l hsh)).elim

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7 launch_c7 port_keyed delayLaunch_notBr tdmLaunch_notBr)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_brbr)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn recvTdn_functional)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

theorem trv_name_hasV (s : Tile.Construction.Travel.TrvControl.State) :
    'V' ∈ (Tile.Construction.Travel.TrvControl.sourceStateName s).toList := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_name_head s
  rw [hr]
  simp

theorem trv_private_name_hasV (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.sourceStateName p s).toList := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  simp only [String.toList_append, List.mem_append,
    trv_name_hasV, or_true]

theorem trv_tuple_hasV (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.transitionTuple tr).toList := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple]
  simp only [String.toList_append, List.mem_append,
    trv_private_name_hasV, or_true, true_or]

theorem trv_north_hasV (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.northPortSpell g).toList := by
  cases g <;>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase] <;>
    simp only [String.toList_append, List.mem_append,
      trv_private_name_hasV, trv_tuple_hasV, or_true, true_or]

theorem trv_guide_hasV (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g).toList := by
  cases g <;>
    dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;>
    simp only [String.toList_append, List.mem_append,
      trv_name_hasV, or_true, true_or]

theorem trv_key_hasV (k : Tile.Construction.Travel.TrvKey.Key) :
    'V' ∈ (Tile.Construction.Travel.TrvKey.keyName k).toList := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_keyName_head k
  rw [hr]
  simp

theorem trv_keyed_hasV (k : Tile.Construction.Travel.TrvKey.Key) (base : String) :
    'V' ∈ (Tile.Construction.Travel.TrvRoute.keyed k base).toList := by
  dsimp only [Tile.Construction.Travel.TrvRoute.keyed]
  simp only [String.toList_append, List.mem_append, trv_key_hasV, or_true]

theorem trv_reset_head (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ rest, (Tile.Construction.Travel.TrvSpelling.resetStartSpell p s).toList =
      "c43-r1-reset-start[".toList ++ rest := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.resetStartSpell]
  simp only [String.toList_append, List.append_assoc]
  exact ⟨_, rfl⟩

/-- This includes all raw route constructors; only launch has the north head. -/
theorem tdn_route_north_is_launch (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (h : Char7 'n' (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l)) : l = .launch := by
  cases l <;> first
  | rfl
  | (
    obtain ⟨rest, h⟩ := h
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Core.resetStart, Tile.Construction.Passes.Tdn.Core.shearSpelling,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed] at h
    simp at h)

/-- Both original nextLaunch branches, including final Q6SER, end in brackets. -/
theorem tdn_nextLaunch_endsBr (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    EndsBr (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase]
    apply endsBr_append
    exact endsBr_brbr
  · dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
      Tile.Construction.Passes.Tdn.Core.northBase]
    apply endsBr_append
    exact endsBr_brbr

theorem tdn_north_endsBr {L : String} {d : Direction 3}
    (h : RecvTdn L d) (hn : Char7 'n' L) : EndsBr L := by
  rcases h with ⟨γ, hγ, rfl, -⟩ | ⟨j, p, en, hen, rfl, -⟩
  · exact Tile.Construction.Passes.Tdn.ComponentOrient.station_endsBr γ hγ
  · have hl := tdn_route_north_is_launch j p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) hn
    rw [hl]
    exact tdn_nextLaunch_endsBr j p

theorem trv_station_tdn (γ : Tile.Construction.Travel.J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ = true) {d : Direction 3}
    (h : RecvTdn (Tile.Construction.Travel.J.spellG γ) d) : Tile.Construction.Travel.J.dirG γ =
        d := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, p, s, hg⟩
  · exact ((recvTdn_avoids h).2 (by rw [hg]; exact trv_north_hasV g)).elim
  · exact ((recvTdn_avoids h).2 (by rw [hg]; exact trv_guide_hasV p s g)).elim
  · have hr : d = ym := tdn_reset_head h (by rw [hg]; exact trv_reset_head p s)
    exact hd.trans hr.symm

/-- Checked original source seam: key TDN0 launches pass one. -/
theorem trv_tdn0_recv (p : Tile.Construction.Travel.J.Parity) :
    RecvTdn (Tile.Construction.Travel.J.portSpell p .tdn0 .launch) zm := by
  exact Or.inl ⟨.rdr 0 (Tile.Construction.Passes.Tdn.StructJ.parB p.flip) (.lo false 3),
    rfl, (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct p).1.symm, rfl⟩

/-- Checked original source seam: key TDN1 launches pass four. -/
theorem trv_tdn1_recv (p : Tile.Construction.Travel.J.Parity) :
    RecvTdn (Tile.Construction.Travel.J.portSpell p .tdn1 .launch) zm := by
  exact Or.inl ⟨.rdr 3 (Tile.Construction.Passes.Tdn.StructJ.parB p.flip) (.lo false 3),
    rfl, (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct p).2.1.symm, rfl⟩

/-- Checked original source seam: key TDN3 launches pass ten. -/
theorem trv_tdn3_recv (p : Tile.Construction.Travel.J.Parity) :
    RecvTdn (Tile.Construction.Travel.J.portSpell p .tdn3 .launch) zm := by
  exact Or.inl ⟨.rdr 9 (Tile.Construction.Passes.Tdn.StructJ.parB p.flip) (.lo false 3),
    rfl, (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct p).2.2.symm, rfl⟩

/-- All original launches remain: TRV, DELAY, TDM, and the three TDN seams. -/
theorem trv_launch_tdn (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key)
    {d : Direction 3} (h : RecvTdn (Tile.Construction.Travel.J.portSpell p k .launch) d) :
    inDir .launch = d := by
  have hn : Char7 'n' (Tile.Construction.Travel.J.portSpell p k .launch) := launch_c7 p k
  have hb := tdn_north_endsBr h hn
  cases k with
  | contD =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3))).elim
  | nextD =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3))).elim
  | contT =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3))).elim
  | nextT =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3))).elim
  | delayD => exact (delayLaunch_notBr p.flip .D hb).elim
  | delayT => exact (delayLaunch_notBr p.flip .T hb).elim
  | tdmD => exact (tdmLaunch_notBr p.flip .D hb).elim
  | tdmT => exact (tdmLaunch_notBr p.flip .T hb).elim
  | tdn0 => exact recvTdn_functional _ zm d (trv_tdn0_recv p) h
  | tdn1 => exact recvTdn_functional _ zm d (trv_tdn1_recv p) h
  | tdn3 => exact recvTdn_functional _ zm d (trv_tdn3_recv p) h

theorem trv_tdn_compatible {L : String} {d d' : Direction 3}
    (h : Tile.Construction.Travel.TrvLabelDir.RecvDir L d) (h' : RecvTdn L d') : d = d' := by
  rcases h with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, π, rfl, rfl⟩ | ⟨p, k, rfl, rfl⟩
  · exact trv_station_tdn γ hγ h'
  · by_cases hπ : π = .launch
    · subst hπ
      exact trv_launch_tdn p k h'
    · obtain ⟨base, hb⟩ := port_keyed p k π hπ
      have hv : 'V' ∈ (Tile.Construction.Travel.J.portSpell p k π).toList := by
        rw [hb]
        exact trv_keyed_hasV k base
      exact ((recvTdn_avoids h').2 hv).elim
  · have hv : 'V' ∈ (Tile.Construction.Travel.TrvRoute.resetStart p k).toList := by
      dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
      simp only [String.toList_append, List.mem_append,
        trv_key_hasV, or_true, true_or]
    exact ((recvTdn_avoids h').2 hv).elim

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

theorem functional_proof : Functional Recv := by
  intro L d d' h h'
  rcases h with ht | hl | hn
  · rcases h' with ht' | hl' | hn'
    · exact Tile.Construction.Family.FOrientCore.trv_functional L d d' ht ht'
    · exact trv_lft_compatible ht hl'
    · exact trv_tdn_compatible ht hn'
  · rcases h' with ht' | hl' | hn'
    · exact (trv_lft_compatible ht' hl).symm
    · exact Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_fun L d d' hl hl'
    · exact lft_tdn_compatible hl hn'
  · rcases h' with ht' | hl' | hn'
    · exact (trv_tdn_compatible ht' hn).symm
    · exact (lft_tdn_compatible hl' hn).symm
    · exact Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_functional L d d' hn hn'

end Tile.Construction.Family.FReceivingCompat



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.FReceivingCompat in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL) in
open Tile.Construction.Passes.Tdn.Core (Pass) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL) in
open Tile.Construction.Passes.Tdn.Core (Pass) in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvLabelDir (Char7) in
open Tile.Construction.Travel.TrvStationOrient (EndsBr) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvLabelDir (Char7) in
open Tile.Construction.Travel.TrvStationOrient (EndsBr) in
open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn) in
open Tile.Construction.Family.SelectKeyedRoute (Port) in
open Tile.Construction.Passes.Out.BtermLiftJ (inDir) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy) in
theorem solution :
    Functional Recv :=
  @Tile.Construction.Family.FReceivingCompat.functional_proof
end
