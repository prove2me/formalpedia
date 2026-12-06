-- Prove2me | solution 1 for Tile.Construction.Arm.Parents.tdm_at_serial
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:11:33.44471+00:00
-- url     : https://prove2.me/submissions/03d042a8-1a6f-4c14-87bf-24e16ba9a780

import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

end KernelSnapshot

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Passes.Tdm.ForkFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ForkFamily

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.North

theorem incomingDir_eq_xm : incomingDir = xm := by decide

theorem forkTile_launch (j : Pass) (mu : Mode) (p : Parity) :
    forkTile j mu p zp = some (stationLaunchSpelling j mu p) := by
  simp [forkTile, tile3, incomingDir_eq_xm, xm, zp]

theorem forkTile_reset (j : Pass) (mu : Mode) (p : Parity) :
    forkTile j mu p yp = some (resetStartForkSpelling j mu p) := by
  simp [forkTile, tile3, incomingDir_eq_xm, xm, zp, yp]

end Tile.Construction.Passes.Tdm.ForkFamily



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]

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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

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

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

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

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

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

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

theorem GoodRoute.mono {B B' : Finset (Position 3)} (hB : B ⊆ B') :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → GoodRoute S B' pred ms
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, a :: b :: rest, ⟨⟨out, h1, h2, h3⟩, hr⟩ =>
    ⟨⟨out, h1, h2, fun e he => (h3 e he).imp_right (Or.imp_left (fun h => hB h))⟩,
      GoodRoute.mono hB a.1 (b :: rest) hr⟩

/-- **Good routes glue at a shared move**: a good route ending in `b`, and a
good route starting at `b` behind the last cell of the first, form one. -/
theorem GoodRoute.append {B : Finset (Position 3)} :
    ∀ (A : List (PhysicalMove 3 L)) (pred q : Position 3) (b : PhysicalMove 3 L)
      (C : List (PhysicalMove 3 L)),
      GoodRoute S B pred (A ++ [b]) → GoodRoute S B q (b :: C) →
      (A = [] → q = pred) → (∀ A0 x, A = A0 ++ [x] → q = x.1) →
      GoodRoute S B pred (A ++ b :: C)
  | [], _, q, b, C, _, h2, hq, _ => by
    rw [hq rfl] at h2; exact h2
  | [a], _, q, b, C, h1, h2, _, hl => by
    have hq := hl [] a rfl
    subst hq
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, pred, q, b, C, h1, h2, _, hl => by
    refine ⟨h1.1, ?_⟩
    have := GoodRoute.append (a' :: A) a.1 q b C h1.2 h2 (by simp) (by
      intro A0 x hA
      exact hl (a :: A0) x (by rw [hA]; rfl))
    exact this

/-- **A good route is a checked route**: with the predecessor and the blockers
occupied, the route cells distinct and vacant of the occupied set, a good
route satisfies `RouteOK` for the canonical index (every other face of a
placed tile looks at an occupied cell or admits nothing). -/
theorem routeOK_of_good {B : Finset (Position 3)} :
    ∀ (ms : List (PhysicalMove 3 L)) (pred : Position 3) (occ : Finset (Position 3)),
      GoodRoute S B pred ms → pred ∈ occ → B ⊆ occ → (ms.map Prod.fst).Nodup →
      (∀ m ∈ ms, m.1 ∉ occ) → RouteOK S (canonicalIndex S.tileSet) occ ms
  | [], _, _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, _, _, _ => trivial
  | a :: b :: rest, pred, occ, ⟨⟨out, h1, h2, h3⟩, hr⟩, hpred, hB, hnd, hvac => by
    have hidx := indexedIncoming_eq_incomingTiles S (canonicalIndex S.tileSet)
      (canonicalIndex_checkB S.tileSet)
    refine ⟨⟨out, h1, hvac b (by simp), by rw [hidx]; exact h2, fun e he => ?_⟩, ?_⟩
    · rcases h3 e he with h | h | h
      · exact Or.inl (h ▸ hpred)
      · exact Or.inl (hB h)
      · exact Or.inr (by rw [hidx]; exact h)
    · have hnd' := List.nodup_cons.mp hnd
      refine routeOK_of_good (b :: rest) a.1 (insert a.1 occ) hr (Finset.mem_insert_self _ _)
        (hB.trans (Finset.subset_insert _ _)) hnd'.2 ?_
      intro m hm hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hnd'.1 (h ▸ List.mem_map_of_mem hm)
      · exact hvac m (List.mem_cons_of_mem _ hm) h

end Good

theorem mv_add (c s : Pt) (d : Direction 3) : mv (c + s) d = mv c d + s := by
  simp only [mv]; abel

theorem blk_sub {s : Pt} {Bl : List Pt} {B : Finset (Position 3)}
    (h : ∀ c ∈ Bl, P (c + s) ∈ B) : blk s Bl ⊆ B := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact h c hc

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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute routeOK_of_good)

section Route

variable {L' : Type} [DecidableEq L']

/-- **A checked station is a good route** in any system `S` in which every
producing face of a station tile admits exactly the next tile, every blank
non-receiving face admits nothing, and the fork's exit face admits exactly the
exit tile `X`. -/
theorem good_of_ck (S : System 3 L') (p : Parity) (b final : Bool) (M : Ent → PhysicalTile 3 L')
    (X : PhysicalTile 3 L') (Lall : List Ent)
    (hout : ∀ en ∈ Lall, ∀ en' ∈ Lall, en'.ind.opposite ≠ en.ind →
      en.t en'.ind.opposite = some (inLab en') →
      incomingTiles S (M en) en'.ind.opposite = {M en'})
    (hblank : ∀ en ∈ Lall, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en) e = ∅)
    (hexit : ∀ en ∈ Lall, exitDir final ≠ en.ind → en.t (exitDir final) = some (exitLab final) →
      incomingTiles S (M en) (exitDir final) = {X}) :
    ∀ (pred : Pt) (L : List Ent), (∀ x ∈ L, x ∈ Lall) → stationCk p b final pred L = true →
      GoodRoute S (guardSet b final) (P pred)
        (L.map (fun en => (P en.c, M en)) ++ [(P (exitCell final), X)])
  | _, [], _, _ => trivial
  | pred, [en], hsub, h => by
    have hen := hsub en (by simp)
    simp only [stationCk, stepOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨-, -⟩, ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩⟩ := h
    refine ⟨⟨exitDir final, (by rw [nbr_P, hmv]), hexit en hen hne hlab, fun e he => ?_⟩, trivial⟩
    have := hall e (mem_dirs e)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Option.isNone_iff_eq_none, List.contains_cons, List.contains_nil, Bool.or_false] at this
    rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
    · exact absurd h1 he
    · left; rw [nbr_P, h3]
    · right; right; exact hblank en hen e h4 h5
    · right; left
      rw [nbr_P]
      simp only [guardSet, Finset.mem_insert, Finset.mem_singleton]
      rcases h6 with h6 | h6
      · left; rw [h6]
      · right; rw [h6]
  | pred, en :: en' :: rest, hsub, h => by
    have hen := hsub en (by simp)
    have hen' := hsub en' (by simp)
    simp only [stationCk, stepOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨-, -⟩, ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩⟩, hrest⟩ := h
    refine ⟨⟨en'.ind.opposite, (by rw [nbr_P, hmv]),
      hout en hen en' hen' hne hlab, fun e he => ?_⟩, ?_⟩
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_cons, List.contains_nil, Bool.or_false] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; rw [nbr_P, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        rw [nbr_P]
        simp only [guardSet, Finset.mem_insert, Finset.mem_singleton]
        rcases h6 with h6 | h6
        · left; rw [h6]
        · right; rw [h6]
    · have := good_of_ck S p b final M X Lall hout hblank hexit en.c (en' :: rest)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest
      simpa using this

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

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

/-- Two serial chains joined at a link of the last entry to the first. -/
theorem Serial.append {l₁ l₂ : List Move} (h₁ : Serial l₁) (h₂ : Serial l₂)
    (hj : ∀ (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length),
      SLink (l₁[l₁.length - 1]'(by omega)) (l₂[0]'h₂)) : Serial (l₁ ++ l₂) := by
  intro i h
  rw [List.length_append] at h
  by_cases hi : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
    exact h₁ i hi
  · by_cases hi' : i < l₁.length
    · have he : i = l₁.length - 1 := by omega
      rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
      have h0 : i + 1 - l₁.length = 0 := by omega
      simp only [h0]
      subst he
      exact hj (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h3 : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [h3]
      exact h₂ (i - l₁.length) (by omega)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

/-- **Frame transport of a face match**: two raw tiles meeting with one label on the faces
`e`/`-e`, placed by a native frame with the frozen frame of its turn, are positively linked. -/
theorem frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile f.turn ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile f.turn tb) := by
  refine sLink_of_port (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) ?_
      (Tile.Construction.Frames.Frozen.label f.turn l) ?_ ?_
  · show Position.translate _ (f.place pb) = f.place pa
    rw [← place_step, hpos]
  · show Tile.Construction.Frames.Frozen.tile f.turn tb
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, hb]; rfl
  · show Tile.Construction.Frames.Frozen.tile f.turn ta
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, ha]; rfl

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

theorem head?_append_of {l m : List Move} {y : Move} (h : l.head? = some y) :
    (l ++ m).head? = some y := by
  cases l with
  | nil => simp at h
  | cons x t => simpa using h

section Root

variable (root : Root)

theorem origin_pos {Lb : Type} [DecidableEq Lb] {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    {s : ℤ}
    (h : D.shift = pos s 0 0) (k : ℕ) : D.origin k = pos ((k : ℤ) * s) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply, h]
  fin_cases a <;> simp [pos]

theorem stationOrigin_pos {Lb : Type} [DecidableEq Lb]
    {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    (h : D.shift = pos (-32) 0 0) {L c : ℕ} (hc : c < L) :
    stationOrigin D L c = pos (32 * (c : ℤ)) 0 0 := by
  unfold stationOrigin
  rw [origin_pos h, origin_pos h]
  funext a
  fin_cases a <;> simp [pos, Position.translate_apply] <;> omega

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

theorem seam_congr {l l' m m' : List Move} (h : Seam l m) (hl : l'.getLast? = l.getLast?)
    (hm : m'.head? = m.head?) : Seam l' m' := by
  intro a b ha hb
  rw [hl] at ha; rw [hm] at hb
  exact h a b ha hb

theorem serial_append_of_seam {l m : List Move} (hl : Serial l) (hm : Serial m)
    (hs : Seam l m) : Serial (l ++ m) := by
  refine Tile.Construction.Intake.DeliveryLinks.Serial.append hl hm ?_
  intro h₁ h₂
  apply hs
  · rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  · cases m with
    | nil => simp at h₂
    | cons b t => rfl

theorem ne_nil_of_head? {l : List Move} {y : Move} (h : l.head? = some y) : l ≠ [] := by
  rintro rfl; simp at h

/-- Serial pieces with seams along `Fin (n+1)`. -/
theorem serial_flatMap_succ : ∀ (n : Nat) (g : Fin (n+1) → List Move),
    (∀ c, Serial (g c)) → (∀ c, g c ≠ []) → (∀ c : Fin n, Seam (g c.castSucc) (g c.succ)) →
    Serial ((List.finRange (n+1)).flatMap g) ∧
      ((List.finRange (n+1)).flatMap g).getLast? = (g (Fin.last n)).getLast?
  | 0, g, h1, _, _ => by
    simpa [List.finRange_succ] using h1 0
  | n + 1, g, h1, hne, h3 => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have ih := serial_flatMap_succ n (fun c => g c.succ) (fun c => h1 c.succ) (fun c => hne c.succ)
      (fun c => by
        have h := h3 c.succ
        have hc : c.succ.castSucc = c.castSucc.succ := Fin.ext (by simp)
        rw [hc] at h
        exact h)
    have hlast : (Fin.last n).succ = Fin.last (n+1) := Fin.ext (by simp)
    rw [hlast] at ih
    obtain ⟨y, hy⟩ : ∃ y, (g (1 : Fin (n+2))).head? = some y := by
      cases h : g (1 : Fin (n+2)) with
      | nil => exact absurd h (hne _)
      | cons y t => exact ⟨y, rfl⟩
    have hrest : ((List.finRange (n+1)).flatMap fun c => g c.succ).head? = some y := by
      rw [List.finRange_succ, List.flatMap_cons]
      exact head?_append_of hy
    refine ⟨serial_append_of_seam (h1 0) ih.1 ?_, ?_⟩
    · have h := h3 0
      have h0 : (0 : Fin (n+1)).castSucc = 0 := Fin.ext (by simp)
      have h1' : (0 : Fin (n+1)).succ = 1 := Fin.ext (by simp)
      rw [h0, h1'] at h
      exact seam_congr h rfl (hrest.trans hy.symm)
    · rw [List.getLast?_append, ih.2]
      cases hg : (g (Fin.last (n+1))).getLast? with
      | none =>
        exfalso
        exact hne _ (List.getLast?_eq_none_iff.mp hg)
      | some z => rfl

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Lift.PaintChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- Every move after the first bonds to its predecessor: index form. -/
theorem bondChain_index : ∀ (ms : List SMove), BondChain ms →
    ∀ (k : ℕ) (hk : k + 1 < ms.length), Bonds (ms[k]'(by omega)) (ms[k + 1]'hk)
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | _ :: _ :: _, h, 0, _ => h.1
  | a :: b :: rest, h, k + 1, hk => by
      have hk' : k + 1 < (b :: rest).length := by simpa using hk
      simpa only [List.getElem_cons_succ] using bondChain_index (b :: rest) h.2 k hk'

/-- The prefix of a chain is a chain. -/
theorem BondChain.of_append_left (ys : List SMove) :
    ∀ xs : List SMove, BondChain (xs ++ ys) → BondChain xs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨h.1, BondChain.of_append_left ys (b :: rest) h.2⟩

end Tile.Construction.Passes.Lift.PaintChain

namespace Tile.Construction.Passes.Lift.PaintChain.MoveMap

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- A positive bond of the source glue between adjacent moves is carried. -/
theorem bonds (F : MoveMap G) (a b : PhysicalMove 3 L) (e : Direction 3)
    (hpos : nbr a.1 e = b.1) (hb : 0 < bondStrength G.interactionLaw a.2 b.2 e) :
    Bonds (F.apply a) (F.apply b) :=
  ⟨F.dir e, by rw [apply_fst, apply_fst, ← F.nbr_eq, hpos], F.bond_pos a.2 b.2 e hb⟩

@[simp] theorem relabel_apply (g : L → String) (m : PhysicalMove 3 L) :
    (relabel (G := G) g).apply m = (m.1, GlueLift.liftTile g m.2) := rfl

@[simp] theorem rotate_apply (q : QuarterTurn) (m : SMove) :
    (rotate q).apply m = (q.rotatePosition m.1, Tile.ATAM.rotateTile q m.2) := rfl

@[simp] theorem translate_apply (v : Position 3) (m : SMove) :
    (translate v).apply m = (Position.translate v m.1, m.2) := rfl

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- A native move map carries bonds. -/
theorem MoveMap.bonds_native (F : MoveMap Tile.Construction.Platform.TileNumbering.glue)
    {a b : SMove} (h : Bonds a b) :
    Bonds (F.apply a) (F.apply b) := by
  obtain ⟨e, he, hb⟩ := h
  exact F.bonds a b e he hb

/-- **A native move map carries chains.** -/
theorem BondChain.map (F : MoveMap Tile.Construction.Platform.TileNumbering.glue) :
    ∀ (ms : List SMove), BondChain ms → BondChain (ms.map F.apply)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨F.bonds_native h.1, BondChain.map F (b :: rest) h.2⟩

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

/-- A good step of a reference system is a positive bond of its glue. -/
theorem goodStep_bond {B : Finset (Position 3)} {pred : Position 3} {a b : PhysicalMove 3 L}
    (h : GoodStep S B pred a b) :
    ∃ e : Direction 3, nbr a.1 e = b.1 ∧ 0 < bondStrength S.glue.interactionLaw a.2 b.2 e := by
  obtain ⟨e, hpos, hrecv, -⟩ := h
  refine ⟨e, hpos, ?_⟩
  have hm : b.2 ∈ incomingTiles S a.2 e := by
    rw [hrecv]; exact Finset.mem_singleton_self _
  have hb := (mem_incomingTiles.mp hm).2
  rw [← bondStrength_reverse]
  simpa only [bondStrength, Direction.opposite_opposite] using hb

/-- **A good route of a reference system is a bond chain through any move map.** -/
theorem goodRoute_bondChain (F : MoveMap S.glue) {B : Finset (Position 3)} :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → BondChain (ms.map F.apply)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | pred, a :: b :: rest, h => by
      obtain ⟨e, hpos, hb⟩ := goodStep_bond S h.1
      exact ⟨F.bonds a b e hpos hb, goodRoute_bondChain F a.1 (b :: rest) h.2⟩

end Good

end Tile.Construction.Passes.Lift.PaintChain



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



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

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Tdm.North.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      Tile.Construction.Passes.Tdm.North.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, Tile.Construction.Passes.Tdm.North.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceL, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab allLab_sound tileEqB_sound recvF_eq_of loTile_nxt guideTile_nxt forkTile_nxt readerTile_cur inFace_some guardSet good_of_ck)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem tag_priv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = true) :
    tag j p b l = .prv j p b l := by
  cases l <;> simp_all [isPriv, tag]

theorem tag_nonpriv (j : Pass) (p b b' : Bool) (l : LL) (h : isPriv l = false) :
    tag j p b l = tag j p b' l := by
  cases l <;> simp_all [isPriv, tag]

theorem isPriv_of_cur {l : LL} (h : isCur l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, isPriv]
  | _ => simp_all [isCur, isPriv]

theorem isPriv_of_nxt {l : LL} (h : isNxt l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, isPriv]
  | _ => simp_all [isNxt, isPriv]

/-- A tile carrying only non-private labels is tagged independently of the bit. -/
theorem relabel_tag_of {f : LL → Bool} (hf : ∀ l, f l = true → isPriv l = false)
    {t : PhysicalTile 3 LL} (h : allLab f t = true) (j : Pass) (p b b' : Bool) :
    relabel (tag j p b) t = relabel (tag j p b') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag_nonpriv j p b b' l (hf l hl))

theorem relabel_tag_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_cur) h j p b b'

theorem relabel_tag_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_nxt) h j p b b'

theorem mem_stockG_ctx (j : Pass) (p b : Bool) (en : Ent) (h : en ∈ entsN p b) :
    relabel (tag j p b) en.t ∈ stockG := by
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(j, p, b), Finset.mem_univ _, ?_⟩)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem globSys_tileSet : globSys.tileSet = stockG := rfl

theorem bondG_pos_iff (a : GluePort GLab) (g : GLab) :
    0 < globSys.glue.interactionLaw.strength a (some g) ↔ a = some g := by
  cases a with
  | none => simp [globSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = g
    · subst h
      simp [globSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPhG]
    · simp [globSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

/-- A blank face admits nothing. -/
theorem recvG_blank (t : PhysicalTile 3 GLab) (d : Direction 3) (ht : t d = none) :
    incomingTiles globSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < globSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

theorem ShapeFacts.ent {p b : Bool} (hF : ShapeFacts p b) :
    ∀ en ∈ entsN p b, inOK (par p) b en = true ∧ ∀ e, FaceF (entsN p b) en e :=
  stationCk_ents parentC _ (hF.ck false)

/-- **The receiving face of every station entry.**  In the context `(j, p, b)`
the global label an entry receives has that entry (tagged) as its unique
receiver, on the entry's receiving face.  By cases on the label: private labels
by the search (distinct private labels); scoped labels by their formula tile,
whose tags agree because reader tiles carry only current-state labels and the
LO tail, guide and fork tiles only next-state labels. -/
theorem recv_in (j : Pass) (p b : Bool) (hF : ShapeFacts p b) (en : Ent) (hen : en ∈ entsN p b) :
    recvTile (tag j p b (inLab en)) = some (relabel (tag j p b) en.t) ∧
      dirG (tag j p b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag_priv _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, if_true, Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag_cur (readerTile_cur false .lu) _ _ _ _
      · simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag_nxt (loTile_nxt (par p) n en.t hr) j p false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag_cur hc j p false b]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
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
      rw [relabel_tag_nxt hn j p false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

theorem dirG_tag_nonpriv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = false) :
    dirG (tag j p b l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag, dirG, dirF]
  | _ => simp_all [isPriv, tag, dirG]

/-- **Every face of the reference stock** is the receiving face of its label
(the tile being that label's receiver) or points against it. -/
theorem face_spec (hA : AllShapes) (u : PhysicalTile 3 GLab) (hu : u ∈ stockG) (e : Direction 3)
    (γ : GLab) (h : u e = some γ) :
    (recvTile γ = some u ∧ e = dirG γ) ∨ e = (dirG γ).opposite := by
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨⟨j, p, b⟩, -, hc⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨hin, hface⟩ := (hA p b).ent en hen
    simp only [relabel] at h
    cases ht : en.t e with
    | none => rw [ht] at h; exact absurd h (by simp)
    | some l =>
      rw [ht] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rcases hface e with hb | hind | ⟨l', hl', hcase⟩
      · rw [ht] at hb; exact absurd hb (by simp)
      · subst hind
        have hl : l = inLab en := by rw [inFace_some hin] at ht; exact (Option.some.inj ht).symm
        subst hl
        obtain ⟨h1, h2⟩ := recv_in j p b (hA p b) en hen
        exact Or.inl ⟨h1, h2.symm⟩
      · rw [ht] at hl'
        have hll := Option.some.inj hl'
        subst hll
        rcases hcase with ⟨-, n, hn, he, hln⟩ | ⟨hp, he⟩
        · right
          rw [hln, (recv_in j p b (hA p b) n hn).2]
          exact he
        · right
          rw [dirG_tag_nonpriv _ _ _ _ hp]
          exact he
  · obtain ⟨⟨j, p⟩, -, rfl⟩ := Finset.mem_image.mp hu
    simp only [t0Tile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, by rw [he]; rfl⟩

/-- **The receivers of a producing face are exactly the label's receiver**
(no stock enumeration: `face_spec` decides every candidate by its face). -/
theorem recv_out (hA : AllShapes) (u : PhysicalTile 3 GLab) (d : Direction 3) (γ : GLab)
    (v : PhysicalTile 3 GLab) (hu : u d = some γ) (hd : d = (dirG γ).opposite)
    (hv : recvTile γ = some v) (hvs : v ∈ stockG) (hvf : v (dirG γ) = some γ) :
    incomingTiles globSys u d = {v} := by
  ext w
  rw [mem_incomingTiles, Finset.mem_singleton, hu, bondG_pos_iff, globSys_tileSet]
  constructor
  · rintro ⟨hw, hf⟩
    rcases face_spec hA w hw _ γ hf with ⟨hr, -⟩ | h
    · rw [hv] at hr; exact (Option.some.inj hr).symm
    · rw [hd, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨hvs, ?_⟩
    rw [hd, Direction.opposite_opposite]
    exact hvf

/-- The receivers of the next entry of a station. -/
theorem recv_next (hA : AllShapes) (j : Pass) (p b : Bool) (en en' : Ent)
    (hen' : en' ∈ entsN p b) (hout : en.t en'.ind.opposite = some (inLab en')) :
    incomingTiles globSys (relabel (tag j p b) en.t) en'.ind.opposite =
      {relabel (tag j p b) en'.t} := by
  obtain ⟨h1, h2⟩ := recv_in j p b (hA p b) en' hen'
  refine recv_out hA _ _ (tag j p b (inLab en')) _ ?_ (by rw [h2]) h1
    (mem_stockG_ctx j p b en' hen') ?_
  · simp [relabel, hout]
  · rw [h2]
    simp [relabel, inFace_some ((hA p b).ent en' hen').1]

theorem lu_mem_stock (hA : AllShapes) (j : Pass) (p : Bool) :
    relabel (tag j p false) (readerTileL false .lu) ∈ stockG := by
  obtain ⟨en, hh, -, ht⟩ := (hA p false).head
  rw [← ht]
  exact mem_stockG_ctx j p false en (List.mem_of_mem_head? hh)

/-- The exit face of the fork admits exactly the exit tile. -/
theorem recv_exit (hA : AllShapes) (j : Pass) (p b final : Bool)
    (en : Ent) (hlab : en.t (exitDir final) = some (exitLab final)) :
    incomingTiles globSys (relabel (tag j p b) en.t) (exitDir final) = {exitTile j p b final} := by
  cases final with
  | false =>
    refine recv_out hA _ zp (.rdr j p (.lo false 3)) _ ?_ rfl ?_ (lu_mem_stock hA j p) ?_
    · simp only [exitDir, exitLab, Bool.false_eq_true, if_false] at hlab
      simp [relabel, hlab, tag]
    · simp [recvTile, recvF, tagFor, exitTile]
    · simp [dirG, dirF, exitTile, relabel, readerTileL, tag]
  | true =>
    refine recv_out hA _ yp (.rdr j p .reset) _ ?_ rfl rfl (mem_stockG_t0 j p) ?_
    · simp only [exitDir, exitLab, if_true] at hlab
      simp [relabel, hlab, tag]
    · simp [dirG, dirF, exitTile, t0Tile]

/-- **The station route is a good route of the reference system.** -/
theorem good_glob (hA : AllShapes) (j : Pass) (p b final : Bool) :
    GoodRoute globSys (guardSet b final) (P parentC) (routeG j p b final) :=
  good_of_ck globSys (par p) b final (fun en => relabel (tag j p b) en.t) (exitTile j p b final)
    (entsN p b)
    (fun en _ en' hen' _ hlab => recv_next hA j p b en en' hen' hlab)
    (fun en _ e _ hb => recvG_blank _ _ (by simp [relabel, hb]))
    (fun en _ _ hlab => recv_exit hA j p b final en hlab)
    parentC _ (fun _ hx => hx) ((hA p b).ck final)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map relabel_relabel)

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

/-- The face grammar, kernel-checked on the five fixed blocks. -/
theorem facesOK_true : facesOK = true := by decide +kernel

/-- The block route checks, kernel-checked on the five fixed blocks. -/
theorem routeOK_true : routeOK = true := by decide +kernel

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem routeSys_tileSet : routeSys.tileSet = stockR := rfl

theorem bondR_pos_iff (a : GluePort GR) (g : GR) :
    0 < routeSys.glue.interactionLaw.strength a (some g) ↔ a = some g := by
  cases a with
  | none => simp [routeSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = g
    · subst h
      simp [routeSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPhR]
    · simp [routeSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

theorem recvR_blank (t : PhysicalTile 3 GR) (d : Direction 3) (ht : t d = none) :
    incomingTiles routeSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < routeSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

theorem headE_mem {L : List EntR} (h : ∀ x ∈ L, x ∈ allE) : headE L ∈ allE := by
  cases L with
  | nil => exact luE_mem
  | cons x L => exact h x (by simp)

theorem faceOKR_sound {en : EntR} {nx : List EntR} (hnx : ∀ n ∈ nx, n ∈ allE) {e : Direction 3}
    (h : faceOKR en nx e = true) : FaceR en e := by
  unfold faceOKR at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨n, hn, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨n, hnx n hn, h1, by rw [ht, h2]⟩)

theorem facesCk_sound {last : List EntR} (hl : ∀ n ∈ last, n ∈ allE) :
    ∀ L : List EntR, (∀ x ∈ L, x ∈ allE) → facesCk last L = true →
      ∀ en ∈ L, (en.t en.ind).isSome ∧ ∀ e, FaceR en e
  | [], _, _ => by simp
  | [en], _, h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1, fun e => faceOKR_sound hl (h.2 e (mem_dirs e))⟩
  | en :: en' :: rest, hsub, h => by
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.1.1, fun e => faceOKR_sound (by simpa using hsub en' (by simp))
        (h.1.2 e (mem_dirs e))⟩
    · exact facesCk_sound hl (en' :: rest) (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
        h.2 x hx

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

/-- **The route face grammar**: every entry has a non-blank receiving face and
every face is blank, receiving, or producing towards a receiving face. -/
theorem faces_all : ∀ en ∈ allE, (en.t en.ind).isSome ∧ ∀ e, FaceR en e := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := h
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  intro en hen
  simp only [allE, List.mem_append, List.mem_singleton] at hen
  rcases hen with ((((hen | hen) | hen) | hen) | hen) | rfl
  · exact facesCk_sound (by simp [headE_mem sLt, headE_mem sH]) eT sT h1 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLt h2 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLf h3 en hen
  · exact facesCk_sound (by simp [headE_mem sLf, headE_mem sH]) eW sW h4 en hen
  · exact facesCk_sound (by simp [luE_mem]) eH sH h5 en hen
  · exact facesCk_sound (by simp) [luE] (by simp [luE_mem]) h6 luE (by simp)

theorem nodup_all : (allE.map inLabR).Nodup := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem inFaceR (en : EntR) (h : (en.t en.ind).isSome = true) :
    en.t en.ind = some (inLabR en) := by
  unfold inLabR
  cases ht : en.t en.ind with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l => rfl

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
theorem recvR_in (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    recvR (tagR j p (inLabR en)) = some (relabel (tagR j p) en.t) ∧
      dirR (tagR j p (inLabR en)) = en.ind := by
  simp only [tagR, recvR, dirR, searchR, find_allE nodup_all hen]
  exact ⟨rfl, rfl⟩

theorem face_specR (u : PhysicalTile 3 GR) (hu : u ∈ stockR) (e : Direction 3) (γ : GR)
    (h : u e = some γ) : (recvR γ = some u ∧ e = dirR γ) ∨ e = (dirR γ).opposite := by
  obtain ⟨⟨j, p⟩, -, hc⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  obtain ⟨hin, hface⟩ := faces_all en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨n, hn, he, hl⟩
    · rw [ht] at hb; exact absurd hb (by simp)
    · subst hind
      have hl : l = inLabR en := by rw [inFaceR en hin] at ht; exact (Option.some.inj ht).symm
      subst hl
      obtain ⟨h1, h2⟩ := recvR_in j p en hen
      exact Or.inl ⟨h1, h2.symm⟩
    · rw [ht] at hl
      have hll := Option.some.inj hl
      subst hll
      right
      rw [(recvR_in j p n hn).2]
      exact he

/-- **The receivers of a producing route face** are exactly the next entry. -/
theorem recvR_next (j : Pass) (p : Bool) (en n : EntR) (hn : n ∈ allE)
    (hout : en.t n.ind.opposite = some (inLabR n)) :
    incomingTiles routeSys (relabel (tagR j p) en.t) n.ind.opposite =
      {relabel (tagR j p) n.t} := by
  obtain ⟨h1, h2⟩ := recvR_in j p n hn
  ext w
  rw [mem_incomingTiles, Finset.mem_singleton, show relabel (tagR j p) en.t n.ind.opposite =
    some (tagR j p (inLabR n)) by simp [relabel, hout], bondR_pos_iff, routeSys_tileSet]
  constructor
  · rintro ⟨hw, hf⟩
    rcases face_specR w hw _ _ hf with ⟨hr, -⟩ | h
    · rw [h1] at hr; exact (Option.some.inj hr).symm
    · rw [h2, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨mem_stockR j p n hn, ?_⟩
    rw [Direction.opposite_opposite]
    simp [relabel, inFaceR n (faces_all n hn).1]

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P nbr_P mv_add blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

/-- **A checked block is a good route at every shift** in any system whose
receivers on the route entries are the next entries. -/
theorem block_good (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (Bl : List Pt) (nx : EntR) (s : Pt)
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (hnx : ∃ n ∈ allE, n.t = nx.t ∧ n.ind = nx.ind) :
    ∀ (pred : Pt) (L : List EntR), (∀ x ∈ L, x ∈ allE) → blockCk Bl nx pred L = true →
      GoodRoute S (blk s Bl) (P (pred + s)) (L.map (mvS M s) ++ [mvS M s nx])
  | _, [], _, _ => trivial
  | pred, [en], hsub, h => by
    have hen := hsub en (by simp)
    obtain ⟨n, hn, hnt, hni⟩ := hnx
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩ := h
    have hl : inLabR nx = inLabR n := by simp [inLabR, hnt, hni]
    refine ⟨⟨nx.ind.opposite, ?_, ?_, fun e he => ?_⟩, trivial⟩
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · simp only [mvS]
      rw [← hni, ← hnt]
      exact hout en hen n hn (by rw [hni]; exact hne) (by rw [hni, hlab, hl])
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
  | pred, en :: en' :: rest, hsub, h => by
    have hen := hsub en (by simp)
    have hen' := hsub en' (by simp)
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩, hrest⟩ := h
    refine ⟨⟨en'.ind.opposite, ?_, hout en hen en' hen' hne hlab, fun e he => ?_⟩, ?_⟩
    · simp only [List.map_cons, List.cons_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
    · have := block_good S M Bl nx s hout hblank hnx en.c (en' :: rest)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest
      simpa [mvS] using this

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute GoodRoute.mono GoodRoute.append blk_sub)

variable {L' : Type} [DecidableEq L']

theorem mem_BR {n : ℕ} {c : Pt} (h : c ∈ blockersR n) : P c ∈ BR n :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem glue {S : System 3 L'} {B : Finset (Position 3)} (L : List EntR)
    (f : EntR → PhysicalMove 3 L') (pred : Position 3) (b : PhysicalMove 3 L')
    (C : List (PhysicalMove 3 L')) (c : Pt) (hL : L.getLast?.map EntR.c = some c)
    (h1 : GoodRoute S B pred (L.map f ++ [b]))
    (h2 : ∀ en, L.getLast? = some en → en.c = c → GoodRoute S B (f en).1 (b :: C)) :
    GoodRoute S B pred (L.map f ++ b :: C) := by
  cases hl : L.getLast? with
  | none => rw [hl] at hL; simp at hL
  | some en =>
    have hc : en.c = c := by rw [hl] at hL; simpa using hL
    refine GoodRoute.append _ pred (f en).1 b C h1 (h2 en hl hc) (fun h => ?_) (fun A0 x hx => ?_)
    · have : L = [] := by simpa using h
      subst this; simp at hl
    · have hne : L ≠ [] := by rintro rfl; simp at hl
      rw [← List.dropLast_append_getLast hne, List.map_append, List.map_singleton] at hx
      have := (List.append_inj' hx rfl).2
      simp only [List.cons.injEq, and_true] at this
      rw [← this]
      rw [List.getLast?_eq_some_getLast hne] at hl
      simp only [Option.some.injEq] at hl
      rw [hl]

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

theorem guide_shift (m : ℕ) (hm : 1 ≤ m) : ((-1, 8, 6) : Pt) + sh32 (m : ℤ) = guideC (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem guide_shift' (n : ℕ) (hn : 1 ≤ n) :
    ((31, 8, 6) : Pt) + sh32 ((n : ℤ) - 1) = guideC (n - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem pt_shift (a b : Pt) (i j : ℤ) (h1 : a.1 + 32 * i = b.1 + 32 * j) (h2 : a.2 = b.2) :
    a + sh32 i = b + sh32 j := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq] at h2 ⊢
  exact ⟨h1, by rw [h2]⟩

omit [DecidableEq L'] in
theorem mvS_shE {M : PhysicalTile 3 LR → PhysicalTile 3 L'} (en : EntR) (m : ℤ) :
    mvS M (sh32 m) (shE (-32) en) = mvS M (sh32 (m - 1)) en := by
  simp only [mvS, shE]
  congr 2
  apply pt_shift <;> simp; ring

omit [DecidableEq L'] in
theorem segG_succ (lo : Bool → List EntR) (w : List EntR)
    (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n m : ℕ) :
    segG lo w M n (m + 1) =
      (lo (decide (m + 1 = n)) ++ w).map (mvS M (sh32 (m : ℤ))) ++ segG lo w M n m := by
  simp [segG, List.range_succ, List.reverse_append]

omit [DecidableEq L'] in
theorem map_cons_head (g : EntR → PhysicalMove 3 L') (L : List EntR) (hL : L ≠ [])
    (R : List (PhysicalMove 3 L')) : L.map g ++ R = g (headE L) :: (L.tail.map g ++ R) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x L => rfl

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

theorem good_segG : ∀ m, m ≤ n →
    GoodRoute S (BR n) (P ((31, 8, 5) + sh32 ((m : ℤ) - 1)))
      (segG lo w M n m ++ (h ++ [lu]).map (mvS M (sh32 0)))
  | 0, _ => by
    have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
      apply pt_shift <;> simp
    simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
      List.map_append, List.map_singleton, he]
    exact hH
  | m + 1, hm => by
    have ih := good_segG m (by omega)
    have hpred : ((31, 8, 5) : Pt) + sh32 (((m + 1 : ℕ) : ℤ) - 1) = (31, 8, 5) + sh32 (m : ℤ) := by
      apply pt_shift <;> simp
    rw [segG_succ, List.map_append, List.append_assoc, List.append_assoc, hpred,
      map_cons_head _ w nW]
    refine glue (lo _) _ _ _ _ (30, 8, 5) (eLo _) (hLo _ _) ?_
    intro en _ hc
    rw [show (mvS M (sh32 (m : ℤ)) en).1 = P ((30, 8, 5) + sh32 (m : ℤ)) by simp [mvS, hc],
      ← map_cons_head _ w nW]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        Nat.cast_zero, List.map_append]
      rw [map_cons_head _ h nH]
      refine glue w _ _ _ _ (-1, 8, 5) eWl hWl ?_
      intro en' _ hc'
      have := good_segG 0 (by omega)
      simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        List.map_append] at this
      rw [map_cons_head _ h nH] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
        apply pt_shift <;> simp
      rw [show (mvS M (sh32 0) en').1 = P ((-1, 8, 5) + sh32 0) by simp [mvS, hc'], ← he]
      exact this
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hf' : decide (m' + 1 = n) = false := by simp; omega
      rw [segG_succ, hf', List.map_append, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)]
      have hW := hWc (m' + 1) (by omega) (by omega)
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hW
      refine glue w _ _ _ _ (-1, 8, 5) eWl hW ?_
      intro en' _ hc'
      have := ih
      rw [segG_succ, hf', List.map_append, List.append_assoc, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((m' + 1 : ℕ) : ℤ) - 1) =
          (-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ) := by
        apply pt_shift <;> simp; ring
      rw [show (mvS M (sh32 ((m' + 1 : ℕ) : ℤ)) en').1 = P ((-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ))
        by simp [mvS, hc'], ← he]
      simpa only [List.append_assoc, List.append_eq] using this

end Generic

/-- Fixed facts about the block ends. -/
theorem ends_facts :
    eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW ≠ [] ∧ eH ≠ [] ∧ eLo true ≠ [] ∧ eLo false ≠ [] := by
  have h : eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW.isEmpty = false ∧ eH.isEmpty = false ∧ (eLo true).isEmpty = false ∧
    (eLo false).isEmpty = false := by decide +kernel
  simp only [List.isEmpty_eq_false_iff] at h
  exact h

theorem block_facts : blockCk [(31, 8, 6)] (headE (eLo true)) (31, 1, 0) eT = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo true) = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo false) = true ∧
    blockCk [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (30, 8, 5) eW = true ∧
    blockCk [(-1, 8, 4)] (headE eH) (30, 8, 5) eW = true ∧
    blockCk [] luE (-1, 8, 5) eH = true := by
  have h := routeOK_true
  simp only [routeOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The keyed route is a good route** of any system with the route receivers,
behind the last station's fork, against the guide cells and the head guard. -/
theorem good_routeM (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    GoodRoute S (BR n) (P ((31, 1, 0) + sh32 ((n : ℤ) - 1))) (routeM M n) := by
  obtain ⟨hT, hLt, hLf, hWc, hWl, hH⟩ := block_facts
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  obtain ⟨eTl, eLt, eLf, eWl, nW, nH, nLt, nLf⟩ := ends_facts
  have bg := fun Bl nx s (hnx : ∃ n ∈ allE, n.t = EntR.t nx ∧ n.ind = EntR.ind nx) =>
    block_good S M Bl nx s hout hblank hnx
  have hseg := good_segG S M eLo eW eH luE n
    (fun f s => GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] (headE eW) s ⟨_, headE_mem sW, rfl, rfl⟩ (31, 8, 5) (eLo f)
        (by cases f <;> assumption) (by cases f <;> assumption)))
    (fun m hm1 hmn => by
      have h := bg [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (sh32 (m : ℤ))
        ⟨_, headE_mem sLf, rfl, rfl⟩ (30, 8, 5) eW sW hWc
      rw [mvS_shE] at h
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [guide_shift m hm1]
      exact mem_BR (List.mem_append_left _ (List.mem_map.mpr
          ⟨m - 1, List.mem_range.mpr (by omega), rfl⟩)))
    (GoodRoute.mono (blk_sub (by
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [sh32_zero, add_zero]
      exact mem_BR (by simp [blockersR]))) _ _
      (bg [(-1, 8, 4)] (headE eH) (sh32 0) ⟨_, headE_mem sH, rfl, rfl⟩ (30, 8, 5) eW sW hWl))
    (GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] luE (sh32 0) ⟨_, luE_mem, rfl, rfl⟩ (-1, 8, 5) eH sH hH))
    (fun f => by cases f <;> assumption) eWl nW nH (fun f => by cases f <;> assumption)
    n le_rfl
  have hTg := GoodRoute.mono (blk_sub (B := BR n) (by
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    rw [guide_shift' n hn]
    exact mem_BR (List.mem_append_left _ (List.mem_map.mpr
        ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩)))) _ _
    (bg [(31, 8, 6)] (headE (eLo true)) (sh32 ((n : ℤ) - 1)) ⟨_, headE_mem sLt, rfl, rfl⟩
      (31, 1, 0) eT sT hT)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hd : decide (n' + 1 = n' + 1) = true := by simp
  have hs : sh32 (((n' + 1 : ℕ) : ℤ) - 1) = sh32 (n' : ℤ) := by push_cast; ring_nf
  rw [routeM, segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt]
  rw [hs] at hTg ⊢
  refine glue eT _ _ _ _ (31, 8, 5) eTl hTg ?_
  intro en _ hc
  have := hseg
  rw [segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt] at this
  rw [show (mvS M (sh32 (n' : ℤ)) en).1 = P ((31, 8, 5) + sh32 (n' : ℤ)) by simp [mvS, hc]]
  rw [show (((n' + 1 : ℕ) : ℤ) - 1) = (n' : ℤ) by push_cast; ring] at this
  simpa only [headM, List.append_assoc] using this

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

theorem routeM_fst {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n : ℕ) :
    (routeM M n).map Prod.fst = (cellsR n).map P := by
  simp [routeM, cellsR, segG, headM, cT, cS, cH, mvS, List.map_map, Function.comp_def,
    List.map_flatMap]

theorem geo_nT : cT.Nodup := by decide +kernel

theorem geo_nS : ∀ f, (cS f).Nodup := by decide +kernel

theorem geo_nH : cH.Nodup := by decide +kernel

theorem geo_T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6) := by
  decide +kernel

theorem geo_S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6) := by decide +kernel

theorem geo_H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧
    c ≠ (-1, 8, 4) := by decide +kernel

theorem geo : Geo := ⟨geo_nT, geo_nS, geo_nH, geo_T, geo_S, geo_H⟩

attribute [local irreducible] cT cS cH

theorem shift_eq (a b : Pt) (i j : ℤ) (h : a + sh32 i = b + sh32 j) :
    a.1 + 32 * i = b.1 + 32 * j ∧ a.2 = b.2 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem mem_segC {n m : ℕ} {c : Pt}
    (h : c ∈ (List.range m).reverse.flatMap (fun i => (cS (decide (i + 1 = n))).map
        (· + sh32 (i : ℤ)))) :
    ∃ i, i < m ∧ ∃ c0 ∈ cS (decide (i + 1 = n)), c = c0 + sh32 (i : ℤ) := by
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, c0, hc0, rfl⟩ := h
  exact ⟨i, hi, c0, hc0, rfl⟩

theorem segC_nodup (n : ℕ) : ∀ m, ((List.range m).reverse.flatMap
    (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ)))).Nodup
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons]
    refine List.Nodup.append ((geo.nS _).map (add_left_injective _)) (segC_nodup n m) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (geo.S _ c hc).1
    have g0 := (geo.S _ c0 hc0).1
    have hi' : (i : ℤ) + 1 ≤ m := by exact_mod_cast hi
    have hc1 : c.1 ≤ 0 := by push_cast at h1; omega
    have hc01 : 31 ≤ c0.1 := by push_cast at h1; omega
    exact g0.2.2.2.1 hc01 (h2 ▸ g.2.2.1 hc1)

/-- **The route cells are distinct.** -/
theorem cellsR_nodup (n : ℕ) (hn : 1 ≤ n) : (cellsR n).Nodup := by
  have G := geo
  refine List.Nodup.append (G.nT.map (add_left_injective _)) ?_ ?_
  · refine List.Nodup.append (segC_nodup n n) (G.nH.map (add_left_injective _)) ?_
    intro a ha hb
    obtain ⟨i, hi, c0, hc0, rfl⟩ := mem_segC ha
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (G.H c hc)
    have g0 := (G.S _ c0 hc0).1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Nat.cast_zero, mul_zero, add_zero] at h1
      have : c = c0 := Prod.ext (by omega) h2
      exact g.2.1 _ (this ▸ hc0)
    · have : (1 : ℤ) ≤ i := by exact_mod_cast hi0
      omega
  · intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    have g := G.T c hc
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
      obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
      have g0 := (G.S _ c0 hc0).1
      have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
      by_cases hin : i + 1 = n
      · subst hin
        simp only [decide_true] at hc0
        have : c = c0 := Prod.ext (by push_cast at h1; omega) h2
        exact g.2.1 (this ▸ hc0)
      · have hi2 : (i : ℤ) + 2 ≤ n := by have := Nat.lt_of_le_of_ne hi hin; omega
        omega
    · obtain ⟨c0, hc0, he⟩ := List.mem_map.mp hb
      obtain ⟨h1, -⟩ := shift_eq _ _ _ _ he
      have g0 := G.H c0 hc0
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      omega

/-- **The route cells are off the blockers and the predecessor.** -/
theorem cellsR_off (n : ℕ) (hn : 1 ≤ n) :
    ∀ c ∈ cellsR n, c ∉ blockersR n ∧ c ≠ predR n := by
  have G := geo
  intro r hr
  have hgu : ∀ (c0 : Pt) (s : ℤ) (i : ℕ), c0 + sh32 s = guideC i → c0.1 + 32 * s = 32 * i + 31 ∧
      c0.2 = (8, 6) := by
    intro c0 s i he
    have := shift_eq c0 (31, 8, 6) s i (by rw [he]; simp [guideC, sh32]; ring)
    exact ⟨by simpa [add_comm] using this.1, this.2⟩
  simp only [blockersR, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    not_or, not_exists, not_and, predR]
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨x1, x2, y2⟩, -, hne⟩ := G.T c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, h2⟩ := hgu c _ i he.symm
      have : c = (31, 8, 6) := Prod.ext (by push_cast at h1 ⊢; omega) h2
      exact hne this
    · have := shift_eq c (-1, 8, 4) _ 0 (by rw [he]; simp [sh32])
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      push_cast at *; omega
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, c, hc, rfl⟩ := mem_segC hr
    obtain ⟨⟨x1, x2, xl, xh, y8⟩, hne⟩ := G.S _ c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, h2⟩ := hgu c _ i he.symm
      by_cases hij : (i : ℤ) = j
      · exact hne (Prod.ext (by omega) h2)
      · have : c.1 ≤ 0 := by omega
        rw [xl this] at h2; simp at h2
    · have hs := shift_eq c (-1, 8, 4) _ 0 (by rw [he]; simp [sh32])
      have hj0 : (0 : ℤ) ≤ j := by positivity
      have hx : c.1 ≤ 0 := by simp at hs; omega
      have h2 := hs.2
      rw [xl hx] at h2; simp at h2
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨x1, x2, y8⟩, -, hne⟩ := G.H c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, -⟩ := hgu c _ i he.symm
      have : (0 : ℤ) ≤ i := by positivity
      simp at h1; omega
    · exact hne (by simpa [sh32_zero] using he)
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective routeOK_of_good)

variable {L' : Type} [DecidableEq L']

/-- **A good keyed route is a checked route** (`RouteOK` for the canonical
index), in any system with the route receivers. -/
theorem routeOK_route (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    RouteOK S (canonicalIndex S.tileSet) (occR n) (routeM M n) := by
  refine routeOK_of_good _ _ _ (good_routeM S M hout hblank n hn)
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Finset.subset_union_left ?_ ?_
  · rw [routeM_fst]; exact (cellsR_nodup n hn).map P_injective
  · intro m hm hocc
    have hm' : m.1 ∈ (routeM M n).map Prod.fst := List.mem_map_of_mem hm
    rw [routeM_fst] at hm'
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm'
    rw [← hce] at hocc
    obtain ⟨h1, h2⟩ := cellsR_off n hn c hc
    rcases Finset.mem_union.mp hocc with h | h
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact h1 (P_injective he ▸ hc')
    · exact h2 (P_injective (Finset.mem_singleton.mp h))

/-- **Non-vacuity**: the route reference system obeys its own law. -/
theorem routeLaw_ref : RouteLaw id routeSys := ⟨rfl, fun _ _ _ _ _ _ => by simp⟩

/-- **The checked keyed route in `U`**, over any number `n ≥ 1` of stations. -/
theorem routeOK_routeJ {F : PhysicalTile 3 GR → PhysicalTile 3 L'} {U : System 3 L'}
    (hR : RouteLaw F U) (j : Pass) (p : Bool) (n : ℕ) (hn : 1 ≤ n) :
    RouteOK U (canonicalIndex U.tileSet) (occR n)
      (routeM (fun t => F (relabel (tagR j p) t)) n) :=
  routeOK_route U _
    (fun en hen n' hn' hne hlab => by
      rw [hR.recv j p en hen _ hne, recvR_next j p en n' hn' hlab, Finset.image_singleton])
    (fun en hen e he hb => by
      rw [hR.recv j p en hen e he, recvR_blank _ _ (by simp [relabel, hb]), Finset.image_empty])
    n hn

/-- The route in the reference system itself. -/
theorem routeOK_routeRef (j : Pass) (p : Bool) (n : ℕ) (hn : 1 ≤ n) :
    RouteOK routeSys (canonicalIndex routeSys.tileSet) (occR n)
      (routeM (fun t => relabel (tagR j p) t) n) :=
  routeOK_routeJ routeLaw_ref j p n hn

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

theorem routeM_split (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) :
    routeM M n = routeBody M n ++ [mvS M (sh32 0) luE] := by
  simp [routeM, routeBody, headM, List.map_append, List.append_assoc]

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS allShapesN globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

theorem headE_eT : (headE eT).c = (31, 2, 0) := by decide

theorem eT_ne : eT ≠ [] := by
  have h : eT.isEmpty = false := by decide
  simpa using h

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem plainTile_eq (j : Fin 4) (t : PhysicalTile 3 String) :
    plainTile j t = Tile.Construction.Frames.Frozen.tile j t :=
  Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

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

-- source: Tile.Construction.Passes.Tdm.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationParents

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem tdm_reader (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.reader j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.readerN b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdm.North.reader, Tile.Construction.Passes.Tdn.StructJ.readerN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile3N, tdmSpell, tdmBase,
      Tile.Construction.Passes.Tdm.North.sa] <;> rfl

theorem tdm_store (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.store j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.storeN p b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.store, Tile.Construction.Passes.Tdn.StructJ.storeN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase, Tile.Construction.Passes.Tdm.North.sa,
      Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell, Function.comp_def] <;> rfl

theorem tdm_returning (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.returning j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.returningN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Tdm.North.returning,
      Tile.Construction.Passes.Tdn.StructJ.returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq,
      true_and]
  simp only [Tile.Construction.Passes.Tdm.North.returnTile,
      Tile.Construction.Passes.Tdn.StructJ.returnTileN,
    Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N]
  congr 1
  split_ifs <;> rfl

theorem tdm_loTail (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.loTail j mu p =
      (Tile.Construction.Passes.Tdn.StructJ.loTailN p).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.loTail, Tile.Construction.Passes.Tdn.StructJ.loTailN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase] <;> rfl

theorem tdm_raw (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.rawNative j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.rawNativeN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.rawNative, Tile.Construction.Passes.Tdn.StructJ.rawNativeN,
    tdm_reader j mu p b, tdm_store j mu p b, tdm_returning j mu p b, tdm_loTail j mu p b]
  simp only [List.map_append]

theorem tdm_patch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3 Tile.Construction.Passes.Tdn.StructJ.patchLo3N
  split_ifs
  · rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace,
      Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    rfl
  · rfl

theorem tdm_withFace_bridge (j : Pass) (mu p b : Bool)
    (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) d
      (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b k o)) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (Tile.Construction.Passes.Lift.Lift1J.setFaceL t d (some (.bridge k o))) := by
  rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
  rfl

theorem tdm_nativePatch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    (let y := Tile.Construction.Passes.Tdm.North.sourceStoreY b
     let x0 := Tile.Construction.Passes.Tdm.North.storeX p
     let x1 : Int := if p then 5 else 3
     if q = pos x0 (y-1) 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
     else if q = pos x0 y 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
     else if q = pos x1 y 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
     else if q = pos x1 (y-1) 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
     else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) (nativePatchN p b q t) := by
  dsimp only [nativePatchN]
  split_ifs <;> simp only [tdm_withFace_bridge]

theorem tdm_native (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.nativeStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.nativeStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.nativeStation, tdm_raw,
    Tile.Construction.Passes.Tdn.StructJ.nativeStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  let patched :=
    if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
    else if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 3
            then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
    else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t
  have hp : patched=Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (nativePatchN p b q t) :=
    tdm_nativePatch j mu p b q t
  change
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdm.North.bridge0 j mu p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched),
              Tile.Construction.Passes.Tdm.North.bridge1 j mu p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)])=
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdn.StructJ.bridge0N p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t)),
              Tile.Construction.Passes.Tdn.StructJ.bridge1N p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b))
  simp_rw [hp,tdm_patch j mu p b q (nativePatchN p b q t)]
  by_cases h0 : q=pos (Tile.Construction.Passes.Tdm.North.storeX p)
      (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2
  · simp only [if_pos h0,List.map_cons,List.map_nil,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      Tile.Construction.Passes.Tdm.North.bridge0,Tile.Construction.Passes.Tdn.StructJ.bridge0N,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
  · by_cases h1 : q=pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3
    · simp only [if_neg h0,if_pos h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        Tile.Construction.Passes.Tdm.North.bridge1,Tile.Construction.Passes.Tdn.StructJ.bridge1N,
            Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
    · simp only [if_neg h0,if_neg h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove] <;> rfl

theorem tdm_outer (j : Pass) (mu p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mu p b
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m) =
    Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)
      (Tile.Construction.Passes.Tdn.StructJ.outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  apply Prod.ext
  · rfl
  · change
      (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) yp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) ym none) zp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 7))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) ym
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) yp none) zm
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 7))
      else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym none) zp
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 7))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp none) zm
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 7))
        else t)
    split_ifs <;> try simp only [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    all_goals rfl

theorem tdm_bridgeTile (j : Pass) (mu p b : Bool)
    (cross : Tile.Construction.Passes.Tdm.StationShear.Crossing) (k : Fin 7) :
    Tile.Construction.Passes.Tdm.StationShear.bridgeTile j mu p b cross k =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.bridgeTileN p b (asTdnCrossing cross) k) := by
  cases cross <;>
    simp only [asTdnCrossing, Tile.Construction.Passes.Tdm.StationShear.bridgeTile,
      Tile.Construction.Passes.Tdm.StationShear.crossed,
          Tile.Construction.Passes.Tdn.StructJ.bridgeTileN] <;>
    split_ifs <;>
    simp only [Tile.Construction.Passes.Tdn.StructJ.shearBridgeTileN,
      Tile.Construction.Family.F0Tdm.shearBridgeTile,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl

theorem tdm_northBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge,
      Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .north k)

theorem tdm_returnBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge,
      Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .returning k)

theorem tdm_ordered (j : Pass) (mu p b : Bool) :
    ordered j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.orderedStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [ordered, tdm_native, Tile.Construction.Passes.Tdn.StructJ.orderedStationN,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, tdm_outer]
  have hpos : (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m).1 = m.1 :=
      rfl
  rw [hpos]
  have hn : Tile.Construction.Passes.Tdn.Station.northAfter
      p=Tile.Construction.Passes.Tdm.StationShear.northAfter p := rfl
  have hr : Tile.Construction.Passes.Tdn.Station.returnAfter
      p=Tile.Construction.Passes.Tdm.StationShear.returnAfter p := rfl
  rw [hn,hr]
  split_ifs <;> simp only [tdm_northBridges j mu p b,tdm_returnBridges j mu p b,
    List.map_append,List.map_cons,List.map_nil]

theorem tdm_guide (j : Pass) (mu p b : Bool) :
    guide j mu p =
      Tile.Construction.Passes.Lift.Lift1J.guidePieceL.map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [guide, Tile.Construction.Passes.Lift.Lift1J.guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile,
    Tile.Construction.Passes.Lift.Lift1J.relabel, Tile.Construction.Passes.Lift.Lift1J.guideTileL]
  split_ifs
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · rfl

theorem tdm_fork (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
          Tile.Construction.Passes.Lift.Lift1J.forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.ForkFamily.forkTile,
    Tile.Construction.Passes.Tdm.ForkFamily.incomingDir_eq_xm,
    Tile.Construction.Passes.Tdm.North.tile3, Tile.Construction.Passes.Lift.Lift1J.relabel,
        Tile.Construction.Passes.Lift.Lift1J.forkTileL]
  split_ifs <;> rfl

/-- Exact full position-and-six-face identity with the ORIGINAL TDM order. -/
theorem actual_tdmStation_eq (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  change ordered j mu p b ++ guide j mu p ++
    [(Tile.Checker.TreeStock.pos 31 1 0,
      Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p)] = _
  rw [Tile.Construction.Passes.Tdn.StructJ.stationN, List.map_append, List.map_append,
    tdm_ordered j mu p b, tdm_guide j mu p b, tdm_fork j mu p b]
  simp [List.map_singleton, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

theorem referenceSpell_tag (j : Pass) (mu p b : Bool)
    (l : LL) :
    referenceSpell j mu p b
        (Tile.Construction.Passes.Tdn.StructJ.tag
          (⟨j.val, by omega⟩ : Tile.Construction.Passes.Tdn.Core.Pass) p b l) =
      tdmSpell j mu p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

/-- Requested positive-chain leaf: arbitrary original TDM pass/mode/parity/bit. -/
theorem tdm_station_chain (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu p b : Bool) :
    Tile.Construction.Passes.Lift.PaintChain.BondChain
        (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b) := by
  let jj : Tile.Construction.Passes.Tdn.Core.Pass := ⟨j.val, by omega⟩
  let F : Tile.Construction.Passes.Lift.PaintChain.MoveMap
      Tile.Construction.Passes.Tdn.StructJ.globSys.glue :=
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.relabel
        (G := Tile.Construction.Passes.Tdn.StructJ.globSys.glue)
      (referenceSpell j mu p b)
  have hroute : Tile.Construction.Passes.Lift.PaintChain.BondChain
      ((Tile.Construction.Passes.Tdn.StructJ.routeG jj p b false).map F.apply) :=
    Tile.Construction.Passes.Lift.PaintChain.goodRoute_bondChain
        Tile.Construction.Passes.Tdn.StructJ.globSys F
      (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
      (Tile.Construction.Passes.Tdn.StructJ.routeG jj p b false)
      (Tile.Construction.Passes.Tdn.StructJ.good_glob
          Tile.Construction.Passes.Tdn.StructJ.allShapesN jj p b false)
  have hstation :
      (((Tile.Construction.Passes.Tdn.StructJ.entsN p b).map fun en =>
        (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.tag jj
              p b) en.t)).map F.apply) =
        Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b := by
    calc
      _ = (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
            (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
        rw [← Tile.Construction.Passes.Tdn.StructJ.entsN_map]
        simp only [List.map_map]
        apply List.map_congr_left
        intro en hen
        change (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          GlueLift.liftTile (referenceSpell j mu p b) (Tile.Construction.Passes.Lift.Lift1J.relabel
              (Tile.Construction.Passes.Tdn.StructJ.tag jj p b) en.t))=
          (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
              Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) en.t)
        apply Prod.ext
        · rfl
        · funext e
          simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,GlueLift.liftTile_apply,
              Option.map_map]
          apply congrArg (fun h : LL → String => (en.t e).map h)
          funext l
          exact referenceSpell_tag j mu p b l
      _ = Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b :=
        (actual_tdmStation_eq j mu p b).symm
  have hwhole :
      Tile.Construction.Passes.Lift.PaintChain.BondChain
        (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b ++
          [F.apply (Tile.Construction.Passes.Out.BtermLiftJ.P
              (Tile.Construction.Passes.Lift.Lift1J.exitCell false),
            Tile.Construction.Passes.Tdn.StructJ.exitTile jj p b false)]) := by
    simpa only [Tile.Construction.Passes.Tdn.StructJ.routeG, List.map_append,
      List.map_singleton, hstation] using hroute
  exact Tile.Construction.Passes.Lift.PaintChain.BondChain.of_append_left
    [F.apply (Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Lift.Lift1J.exitCell false),
      Tile.Construction.Passes.Tdn.StructJ.exitTile jj p b false)]
    _ hwhole

end Tile.Construction.Passes.Tdm.StationParents



end

-- source: Tile.Construction.Passes.Delay.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationParents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun NativeFrame SourcePiece Engine columnOrigin delayTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- One checked station step supplies the *positive source bond*. It is
obtained from indexedIncoming and canonical index soundness, not merely
from adjacency, or from a fabricated GoodStep certificate. -/
theorem localStep_positive
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    {B : Finset (Position 3)} {a b : PhysicalMove 3 L}
    {out : Direction 3}
    (h : LocalStepOK S index B ⟨a, out, b⟩) :
    ∃ e : Direction 3,
      nbr a.1 e = b.1 ∧
      0 < bondStrength S.glue.interactionLaw a.2 b.2 e := by
  obtain ⟨hpos, _, hrecv, _⟩ := h
  refine ⟨out, hpos, ?_⟩
  have hm : b.2 ∈ incomingTiles S a.2 out := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex a.2 out]
    rw [hrecv]
    exact Finset.mem_singleton_self _
  have hb := (mem_incomingTiles.mp hm).2
  rw [← bondStrength_reverse]
  simpa only [bondStrength, Direction.opposite_opposite] using hb

/-- Generic RouteOK recursion, preserving its source occupancy update.
Each adjacent source step is mapped by a genuine positive-bond MoveMap. -/
theorem routeOK_bondChain
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    (F : Tile.Construction.Passes.Lift.PaintChain.MoveMap S.glue) :
    ∀ (B : Finset (Position 3)) (route : List (PhysicalMove 3 L)),
      RouteOK S index B route →
      Tile.Construction.Passes.Lift.PaintChain.BondChain (route.map F.apply)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | B, a :: b :: rest, h => by
      obtain ⟨out, hstep⟩ := h.1
      obtain ⟨e, hp, hb⟩ :=
        localStep_positive S index hindex hstep
      exact ⟨F.bonds a b e hp hb,
        routeOK_bondChain S index hindex F
          (insert a.1 B) (b :: rest) h.2⟩

end

end Tile.Construction.Passes.Delay.StationParents



end

-- source: Tile.Construction.Passes.Tdm.TdnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

noncomputable section

/-- Pointwise tile spelling commutes with the whole structural return
grammar, including its original reversed segment order. -/
theorem routeM_map {L : Type} [DecidableEq L] {K : Type} [DecidableEq K]
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 L) (g : L → K)
        (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map (relabelMove g)=
      Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel g (M t)) n := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeM,Tile.Construction.Passes.Tdn.RouteJ.headM,
      Tile.Construction.Passes.Tdn.RouteJ.segG,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def,
        Tile.Construction.Passes.Tdn.RouteJ.mvS,relabelMove]
  rfl

/-- The complete emitted shared return body has positive bonds under any
original source spelling. Only the reference next-pass LU is discarded. -/
theorem routeBody_chain (g : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) (n : Nat)
    (hn : 1 ≤ n) :
    BondChain (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile g) n) := by
  let tag := Tile.Construction.Passes.Tdn.RouteJ.tagR (0 : Tile.Construction.Passes.Tdn.Core.Pass)
      false
  let spell : Tile.Construction.Passes.Tdn.RouteJ.GR → String := fun x => g x.2.2
  have hr := Tile.Construction.Passes.Tdn.RouteJ.routeOK_routeRef
      (0 : Tile.Construction.Passes.Tdn.Core.Pass) false n hn
  have hc := Tile.Construction.Passes.Delay.StationParents.routeOK_bondChain
      Tile.Construction.Passes.Tdn.RouteJ.routeSys
    (canonicalIndex Tile.Construction.Passes.Tdn.RouteJ.routeSys.tileSet)
    (canonicalIndex_checkB Tile.Construction.Passes.Tdn.RouteJ.routeSys.tileSet)
    (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell) _ _ hr
  have hm :
      ((Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
        (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell).apply)=
      Tile.Construction.Passes.Tdn.RouteJ.routeM (GlueLift.liftTile g) n := by
    change (Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
        (relabelMove spell)=_
    rw [routeM_map]
    apply congrArg (fun M => Tile.Construction.Passes.Tdn.RouteJ.routeM M n)
    funext t
    rw [relabel_relabel]
    rfl
  change BondChain ((Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
    (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell).apply) at hc
  rw [hm,Tile.Construction.Passes.Tdn.RouteJ.routeM_split] at hc
  exact BondChain.of_append_left _ _ hc

/-- The original return body starts at the reset-tail entry, with its
complete spelled tile; the remaining route stays opaque. -/
theorem routeBody_head (g : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile g) n).head?=
      some (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,2,
          0)+Tile.Construction.Passes.Tdn.RouteJ.sh32 ((n:ℤ)-1)),
        GlueLift.liftTile g (Tile.Construction.Passes.Tdn.RouteJ.headE
            Tile.Construction.Passes.Tdn.RouteJ.eT).t) := by
  unfold Tile.Construction.Passes.Tdn.RouteJ.routeBody
  rw [Tile.Construction.Passes.Tdn.RouteJ.map_cons_head _ _
      Tile.Construction.Passes.Tdn.RouteJ.eT_ne]
  simp only [List.head?_cons,Tile.Construction.Passes.Tdn.RouteJ.mvS,
      Tile.Construction.Passes.Tdn.RouteJ.headE_eT]

/-- The single entry tile's reset input is retained by arbitrary source
spelling, without inspecting any other route tile. -/
theorem routeBody_head_input (g : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) :
    (GlueLift.liftTile g (Tile.Construction.Passes.Tdn.RouteJ.headE
        Tile.Construction.Passes.Tdn.RouteJ.eT).t) Tile.Checker.TreeStock.ym=
      some (g .resetStart) := rfl

/-- The actual TDM return uses its original mode and parity spelling. -/
theorem tdm_route_chain (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) (n : Nat)
    (hn : 1 ≤ n) :
    BondChain (Tile.Construction.Passes.Tdn.RouteJ.routeBody
      (GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p)) n) :=
  routeBody_chain _ n hn

end

end Tile.Construction.Passes.Tdm.TdnParents



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.Tail

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- A positive native bond keeps its complete tiles under the installed
outer renderer and the native frame. -/
theorem native_bond_link (f : NativeFrame) {a b : Tile.Construction.Passes.Lift.PaintChain.SMove}
    (h : Tile.Construction.Passes.Lift.PaintChain.Bonds a b) :
    SLink (f.place a.1,plainTile f.turn a.2) (f.place b.1,plainTile f.turn b.2) := by
  obtain ⟨e,hpos,hbond⟩ := h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (a.2 e) (b.2 e.opposite) at hbond
  obtain ⟨l,ha,hb,-⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hbond
  rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
  refine Tile.Construction.Intake.DeliveryLinks.frame_sLink f a.1 b.1 a.2 b.2 e.opposite ?_ l hb ?_
  · rw [←hpos]
    exact nbr_nbr_opposite _ _
  · rw [Direction.opposite_opposite]
    exact ha

/-- An original whole-pass native chain becomes a serial list of the exact
placed, fully rendered source moves. -/
theorem native_chain_serial (f : NativeFrame) (l :
    List Tile.Construction.Passes.Lift.PaintChain.SMove)
    (h : Tile.Construction.Passes.Lift.PaintChain.BondChain l) :
    Serial (placed f (l.map fun m => (m.1,plainTile f.turn m.2))) := by
  intro i hi
  simp only [placed,List.length_map] at hi
  simp only [placed,List.getElem_map]
  exact native_bond_link f (Tile.Construction.Passes.Lift.PaintChain.bondChain_index l h i hi)

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

end Travel

/-- A nonempty finite list of serial blocks with consecutive seams retains
the exact last block's endpoint. -/
theorem serial_blocks {L : Nat} (hL : 0 < L) (g : Fin L → List Move)
    (hs : ∀ c, Serial (g c)) (hne : ∀ c, g c ≠ [])
    (hseam : ∀ i j : Fin L, i.val+1=j.val → Tile.Construction.Passes.Fup.Links.Seam (g i) (g j)) :
    Serial ((List.finRange L).flatMap g) ∧
      ∀ c : Fin L, c.val+1=L → ((List.finRange L).flatMap g).getLast?=(g c).getLast? := by
  cases L with
  | zero => omega
  | succ n =>
    have h := Tile.Construction.Passes.Fup.Links.serial_flatMap_succ n g hs hne
      (fun c => hseam c.castSucc c.succ rfl)
    refine ⟨h.1,?_⟩
    intro c hc
    have he : c=Fin.last n := Fin.ext (by simp only [Fin.val_last];omega)
    rw [he]
    exact h.2

/-- The complete original TDM station keeps both bridge chains, guide
and fork under its actual source-column translation and full renderer. -/
theorem tdmStation_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (c : Fin w.bits.length) (f : NativeFrame) :
    Serial (placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn)) := by
  have hc := Tile.Construction.Passes.Lift.PaintChain.BondChain.map
    (Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate
        (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val))
    _ (Tile.Construction.Passes.Tdm.StationParents.tdm_station_chain j mode p
        (w.bits[c.val]'c.isLt))
  exact native_chain_serial f _ hc

/-- The original TDM return body uses its complete mode-specific spelling. -/
theorem tdmRoute_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (f : NativeFrame) (hL : 1 ≤ w.bits.length) :
    Serial (placed f ((SourcePiece.tdmRoute w j mode p).moves f.turn)) := by
  exact native_chain_serial f _ (Tile.Construction.Passes.Tdm.TdnParents.tdm_route_chain j mode p
      w.bits.length hL)

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

/-- Adjacent source columns meet at the fork's vertical launch and the
next complete reader LU. -/
theorem column_next {L : Nat} (i j : Fin L) (hij : i.val+1=j.val) :
    nbr (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin L i.val)
        (pos 31 1 0)) zp=
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin L j.val)
          (pos (-1) 1 1) := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq i.isLt,
      Tile.Construction.Passes.Fup.Links.columnOrigin_eq j.isLt]
  funext a
  fin_cases a <;> simp [nbr,Position.translate_apply,pos,zp,
    Direction.step,AxisSign.coefficient,Pi.single_apply] <;> omega

/-- The last fork meets the genuine reset-tail entry in the same word's
emitted return body. -/
theorem column_route {L : Nat} (c : Fin L) (hc : c.val+1=L) :
    nbr (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin L c.val)
        (pos 31 1 0)) yp=
      Tile.Construction.Passes.Out.BtermLiftJ.P ((31,2,0)+Tile.Construction.Passes.Tdn.RouteJ.sh32
          ((L:ℤ)-1)) := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq c.isLt]
  have he : (L:ℤ)-1=(c.val:ℤ) := by omega
  rw [he]
  funext a
  fin_cases a <;> simp [nbr,Position.translate_apply,pos,yp,
    Direction.step,AxisSign.coefficient,Pi.single_apply,Tile.Construction.Passes.Out.BtermLiftJ.P,
        Tile.Construction.Passes.Tdn.RouteJ.sh32] <;> omega

/-- A native positive face match transports both complete tiles. -/
theorem face_link (f : NativeFrame) (pa pb : Position 3)
    (ta tb : PhysicalTile 3 String) (e : Direction 3)
    (hp : nbr pa e=pb) (l : String) (ha : ta e=some l) (hb : tb e.opposite=some l) :
    SLink (f.place pa,plainTile f.turn ta) (f.place pb,plainTile f.turn tb) := by
  refine native_bond_link f (a := (pa,ta)) (b := (pb,tb)) ?_
  refine ⟨e,hp,?_⟩
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (ta e) (tb e.opposite)
  rw [ha,hb,GluePhysics.bond_same]
  exact Tile.Construction.Platform.Platform.glue_positive l

end NegativeShear

/-- The actual TDM reader keeps its full original six-face tile. -/
theorem tdm_station_head (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mode p b).head?=
      some (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Passes.Lift.Lift1J.relabel
            (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mode p b)
          (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu)) := by
  obtain ⟨en,hh,hp,ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  rw [Tile.Construction.Passes.Tdm.StationParents.actual_tdmStation_eq j mode p b,
      ←Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map,List.head?_map]
  rw [hh]
  simp only [Option.map_some,Function.comp_apply,Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      hp,ht]
  rfl

/-- The final TDM tile is its actual mode-specific fork. -/
theorem tdm_station_last (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mode p b).getLast?=
      some (Tile.Checker.TreeStock.pos 31 1 0,Tile.Construction.Passes.Tdm.ForkFamily.forkTile j
          mode p) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmStation,List.getLast?_append,
      List.getLast?_singleton,
    Option.some_or]

/-- Both next read bits retain the same original TDM LO input. -/
theorem tdm_station_head_input (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    (Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mode p b)
      (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu)) Tile.Checker.TreeStock.zm=
        some (Tile.Construction.Passes.Tdm.North.lo j mode p 3) := rfl

/-- The exact first full tile of the placed TDM station. -/
theorem tdmStation_head (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
        (Tile.Checker.TreeStock.pos (-1) 1 1)),plainTile f.turn
          (Tile.Construction.Passes.Lift.Lift1J.relabel
              (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mode p (w.bits[c.val]'c.isLt))
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.head?_map]
  rw [tdm_station_head j mode p (w.bits[c.val]'c.isLt)]
  rfl

/-- The original TDM station ends at its actual complete fork. -/
theorem tdmStation_last (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn)).getLast?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
        (Tile.Checker.TreeStock.pos 31 1 0)),plainTile f.turn
            (Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mode p)) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.getLast?_map]
  rw [tdm_station_last j mode p (w.bits[c.val]'c.isLt)]
  rfl

/-- Consecutive TDM source stations use their original LO launch label. -/
theorem tdmStation_seam (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (a b : Fin w.bits.length) (hab : a.val+1=b.val) (f : NativeFrame) :
    Tile.Construction.Passes.Fup.Links.Seam (placed f ((SourcePiece.tdmStation w j mode p a).moves
        f.turn))
      (placed f ((SourcePiece.tdmStation w j mode p b).moves f.turn)) := by
  intro x y hx hy
  rw [tdmStation_last] at hx
  rw [tdmStation_head] at hy
  cases hx
  cases hy
  refine NegativeShear.face_link f _ _ _ _ Tile.Checker.TreeStock.zp
    (NegativeShear.column_next a b hab) (Tile.Construction.Passes.Tdm.North.lo j mode p 3)
    (Tile.Construction.Passes.Tdm.ForkFamily.forkTile_launch j mode p) ?_
  have hd : Tile.Checker.TreeStock.zp.opposite=Tile.Checker.TreeStock.zm := by decide
  rw [hd]
  exact tdm_station_head_input j mode p (w.bits[b.val]'b.isLt)

/-- Every column of the original retained TDM word forms one serial list. -/
theorem tdmStations_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    Serial ((List.finRange w.bits.length).flatMap fun c =>
      placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn)) ∧
      ∀ c : Fin w.bits.length, c.val+1=w.bits.length →
        ((List.finRange w.bits.length).flatMap fun d =>
          placed f ((SourcePiece.tdmStation w j mode p d).moves f.turn)).getLast?=
        (placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn)).getLast? := by
  refine serial_blocks hL _ (fun c => tdmStation_serial w j mode p c f) ?_
    (fun a b hab => tdmStation_seam w j mode p a b hab f)
  intro c
  exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head? (tdmStation_head w j mode p c f)

/-- The complete TDM return starts with its actual reset-tail entry. -/
theorem tdmRoute_head (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool)
    (f : NativeFrame) :
    (placed f ((SourcePiece.tdmRoute w j mode p).moves f.turn)).head?=
      some (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((31,2,0)+Tile.Construction.Passes.Tdn.RouteJ.sh32 ((w.bits.length:ℤ)-1))),
        plainTile f.turn
            (GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p)
          (Tile.Construction.Passes.Tdn.RouteJ.headE
              Tile.Construction.Passes.Tdn.RouteJ.eT).t)) := by
  simp only [SourcePiece.moves,placed,List.head?_map]
  rw [Tile.Construction.Passes.Tdm.TdnParents.routeBody_head
      (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p) w.bits.length]
  rfl

/-- The original last TDM fork bonds to its own complete return body. -/
theorem tdmStations_route_seam (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    Tile.Construction.Passes.Fup.Links.Seam ((List.finRange w.bits.length).flatMap fun c =>
      placed f ((SourcePiece.tdmStation w j mode p c).moves f.turn))
      (placed f ((SourcePiece.tdmRoute w j mode p).moves f.turn)) := by
  let c : Fin w.bits.length := ⟨w.bits.length-1,by omega⟩
  have hc : c.val+1=w.bits.length := by dsimp [c];omega
  intro a b ha hb
  rw [(tdmStations_serial w j mode p f hL).2 c hc,tdmStation_last] at ha
  rw [tdmRoute_head] at hb
  cases ha
  cases hb
  refine NegativeShear.face_link f _ _ _ _ Tile.Checker.TreeStock.yp
    (NegativeShear.column_route c hc)
        (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j mode p)
    (Tile.Construction.Passes.Tdm.ForkFamily.forkTile_reset j mode p) ?_
  have hd : Tile.Checker.TreeStock.yp.opposite=Tile.Checker.TreeStock.ym := by decide
  rw [hd,Tile.Construction.Passes.Tdm.TdnParents.routeBody_head_input]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell,
      Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
        Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling]
  rw [show (",TDM" : String)=","++"TDM" from rfl]
  simp only [String.append_assoc]

/-- The complete original TDM pass includes all columns and its entire
emitted return body, with its original mode-specific labels. -/
theorem tdmPieces_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    Serial ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mode p⟩).flatMap fun P =>
      placed f (P.moves f.turn)) := by
  simp only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_append,List.flatMap_map,
      List.flatMap_singleton]
  exact Tile.Construction.Passes.Fup.Links.serial_append_of_seam
      (tdmStations_serial w j mode p f hL).1
    (tdmRoute_serial w j mode p f (by omega)) (tdmStations_route_seam w j mode p f hL)

/-- The original scheduled context supplies the positive TDM word length. -/
theorem tdm_at_serial_proof {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.tdm j mode p⟩ f) :
    Serial ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mode p⟩).flatMap fun P =>
      placed f (P.moves f.turn)) := by
  apply tdmPieces_serial w j mode p f
  have hlen := hA.2.2.1
  have hp := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
  change w.bits.length=_ at hlen
  omega

end

end Tile.Construction.Arm.Parents



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Arm in
open Tile.Construction.Arm.Parents in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile) in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile) in
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit) in
open Tile.Construction.Select.PrefixEffect (OutputPath) in
open Tile.Construction.Select.Tail in
open Tile.Construction.Intake.DeliveryMoves (placed) in
open Tile.Construction.Passes.Lift.PaintChain in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Family.SelectKeyedRoute (Port tailStep) in
open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove) in
open Tile.Checker.TreeStock (pos yp ym zp zm) in
theorem solution :
    ∀ {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.tdm j mode p⟩ f),
    Serial ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mode p⟩).flatMap fun P =>
      placed f (P.moves f.turn)) :=
  @Tile.Construction.Arm.Parents.tdm_at_serial_proof
end
