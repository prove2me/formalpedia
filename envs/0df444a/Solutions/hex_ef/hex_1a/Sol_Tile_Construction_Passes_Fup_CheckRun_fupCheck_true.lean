-- Prove2me | solution 1 for Tile.Construction.Passes.Fup.CheckRun.fupCheck_true
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:30:28.156273+00:00
-- url     : https://prove2.me/submissions/3c30eb61-11a6-4c76-9fe8-3be0cf9bd744

import Definitions.hex_fc.hex_49.Def_Tile_Construction_Passes_Fup_Check
import Theorems.hex_8e.hex_49.Thm_Tile_Construction_Passes_Lift_Lift1J_allShapes
import Theorems.hex_f7.hex_95.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_faces_all
import Theorems.hex_5a.hex_a4.Thm_Tile_Construction_Passes_Fup_G4Codec_enc0_spec
import Theorems.hex_20.hex_ec.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_nodup_all
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.TreeStock
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

variable (N : ℕ)

variable {N}

namespace Stock

variable (s : Stock)

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

variable {s}

variable (s)

variable {s}

variable (s)

variable {s}

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Passes.Lift.CopyFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Shear

@[simp] theorem identity_written (b : Bool) :
    written identityState b = b := by cases b <;> decide

end Tile.Construction.Passes.Lift.CopyFamily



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
    ∀ en ∈ ents p b w, inOK p b en = true ∧ ∀ e, FaceF (ents p b w) en e :=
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
    (en : Ent) (hen : en ∈ ents p b (written s b)) :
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

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Fup.G4CensusReturn
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J

theorem occ_nil_iff (l : LL) : Occ l [] ↔ False := by
  constructor
  · rintro ⟨_, h, _⟩
    cases h
  · intro h
    exact h.elim

theorem occT_nil_iff (l : LL) : OccT l [] ↔ False := by
  constructor
  · rintro ⟨_, h, _⟩
    cases h
  · intro h
    exact h.elim

theorem occ_cons_iff (l : LL) (m : MoveL) (ms : List MoveL) :
    Occ l (m :: ms) ↔ (∃ e, m.2 e = some l) ∨ Occ l ms := by
  constructor
  · rintro ⟨m', hm', e, he⟩
    rcases List.mem_cons.mp hm' with rfl | hm'
    · exact Or.inl ⟨e, he⟩
    · exact Or.inr ⟨m', hm', e, he⟩
  · rintro (⟨e, he⟩ | ⟨m', hm', e, he⟩)
    · exact ⟨m, List.mem_cons.mpr (Or.inl rfl), e, he⟩
    · exact ⟨m', List.mem_cons.mpr (Or.inr hm'), e, he⟩

theorem occT_cons_iff (l : LL) (t : PhysicalTile 3 LL) (ts : List (PhysicalTile 3 LL)) :
    OccT l (t :: ts) ↔ (∃ e, t e = some l) ∨ OccT l ts := by
  constructor
  · rintro ⟨t', ht', e, he⟩
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact Or.inl ⟨e, he⟩
    · exact Or.inr ⟨t', ht', e, he⟩
  · rintro (⟨e, he⟩ | ⟨t', ht', e, he⟩)
    · exact ⟨t, List.mem_cons.mpr (Or.inl rfl), e, he⟩
    · exact ⟨t', List.mem_cons.mpr (Or.inr ht'), e, he⟩

theorem occ_append_iff (l : LL) (A B : List MoveL) : Occ l (A ++ B) ↔ Occ l A ∨ Occ l B := by
  constructor
  · rintro ⟨m, hm, e, he⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl ⟨m, hm, e, he⟩
    · exact Or.inr ⟨m, hm, e, he⟩
  · rintro (⟨m, hm, e, he⟩ | ⟨m, hm, e, he⟩)
    · exact ⟨m, List.mem_append.mpr (Or.inl hm), e, he⟩
    · exact ⟨m, List.mem_append.mpr (Or.inr hm), e, he⟩

theorem before_snd (m : MoveL) (g : LL) (up : Bool) :
    (beforeBridgeL m g up).2 = setFaceL m.2 (if up then yp else ym) (some (.shear g 0)) := rfl

theorem faces6_mem (t : PhysicalTile 3 LL) (e : Direction 3) : t e ∈ faces6 t :=
  Tile.Checker.TreeStock.Stock.dir_cases (fun e => t e ∈ faces6 t) (by simp [faces6])
      (by simp [faces6]) (by simp [faces6])
    (by simp [faces6]) (by simp [faces6]) (by simp [faces6]) e

theorem faces6_exists (t : PhysicalTile 3 LL) (o : Option LL) (h : o ∈ faces6 t) :
    ∃ e, t e = o := by
  simp only [faces6, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨xm, rfl⟩, ⟨xp, rfl⟩, ⟨ym, rfl⟩, ⟨yp, rfl⟩, ⟨zm, rfl⟩, ⟨zp, rfl⟩]

end Tile.Construction.Passes.Fup.G4CensusReturn



end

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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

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
theorem recvR_in (p : Parity) (k : RouteKey) (en : EntR) (hen : en ∈ allE) :
    recvR (tagR p k (inLabR en)) = some (relabel (tagR p k) en.t) ∧
      dirR (tagR p k (inLabR en)) = en.ind := by
  simp only [tagR, recvR, dirR, searchR, find_allE nodup_all hen]
  exact ⟨rfl, rfl⟩

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Fup.G4CensusStation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Fup.G4CensusReturn

theorem occT_labs (l : LL) (ts : List (PhysicalTile 3 LL)) : OccT l ts ↔ l ∈ labsOf ts := by
  unfold labsOf
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, e, he⟩
    exact ⟨t, ht, List.mem_filterMap.mpr ⟨t e, faces6_mem t e, he⟩⟩
  · rintro ⟨t, ht, hm⟩
    obtain ⟨o, ho, hro⟩ := List.mem_filterMap.mp hm
    obtain ⟨e, rfl⟩ := faces6_exists t o ho
    exact ⟨t, ht, e, hro⟩

end Tile.Construction.Passes.Fup.G4CensusStation



end

-- source: Tile.Construction.Passes.Fup.G4CensusRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ

theorem occR_labs (l : LR) (ms : List MoveR) : OccR l ms ↔ l ∈ labsR ms := by
  unfold labsR
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, e, he⟩
    refine ⟨m, hm, List.mem_filterMap.mpr ⟨m.2 e, ?_, he⟩⟩
    exact Tile.Checker.TreeStock.Stock.dir_cases
      (fun e => m.2 e ∈ [m.2 xm, m.2 xp, m.2 ym, m.2 yp, m.2 zm, m.2 zp])
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) e
  · rintro ⟨m, hm, hl⟩
    obtain ⟨o, ho, hro⟩ := List.mem_filterMap.mp hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨m, hm, xm, hro⟩, ⟨m, hm, xp, hro⟩, ⟨m, hm, ym, hro⟩, ⟨m, hm, yp, hro⟩,
      ⟨m, hm, zm, hro⟩, ⟨m, hm, zp, hro⟩]

theorem census_of_checkR (ms : List MoveR) (L : List LR) (h : censusCheckR ms L = true) (l : LR) :
    OccR l ms ↔ l ∈ L := by
  unfold censusCheckR at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ha, hb⟩ := h
  rw [occR_labs]
  constructor
  · intro hm
    have := List.all_eq_true.mp ha l hm
    simpa using this
  · intro hm
    have := List.all_eq_true.mp hb l hm
    simpa using this

theorem route_census (l : LR) : OccR l routeMoves ↔ l ∈ routeLabs :=
  census_of_checkR _ _ (by decide +kernel) l

end Tile.Construction.Passes.Fup.G4CensusRoute



end

-- source: Tile.Construction.Passes.Fup.G4CensusShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Fup.G4CensusReturn

open Tile.Construction.Passes.Fup.G4CensusStation

/-- The seven bridge tiles carry exactly `shear g 0..7`. -/
theorem bridgeMoves_occ (a b : MoveL) (g : LL) (up : Bool) (l : LL) :
    Occ l (bridgeMovesL a b g up) ↔ l ∈ shearOf g := by
  unfold shearOf
  rw [List.mem_map]
  constructor
  · rintro ⟨m, hm, e, he⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
    change bridgeTileL g up k e = some l at he
    have hk := k.isLt
    simp only [bridgeTileL] at he
    split_ifs at he
    all_goals first
      | (injection he with he; exact ⟨k.val, List.mem_range.mpr (by omega), he⟩)
      | (injection he with he; exact ⟨k.val + 1, List.mem_range.mpr (by omega), he⟩)
      | cases he
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    by_cases h7 : k < 7
    · refine ⟨_, List.mem_map.mpr ⟨⟨k, h7⟩, List.mem_finRange _, rfl⟩,
        (if up then (if k = 0 then ym else zm) else (if k = 0 then yp else zp)), ?_⟩
      first
        | simp [bridgeTileL]
        | (cases up <;> by_cases hk0 : k = 0 <;> simp [bridgeTileL, hk0])
    · have hk7 : k = 7 := by omega
      subst hk7
      refine ⟨_, List.mem_map.mpr ⟨⟨6, by decide⟩, List.mem_finRange _, rfl⟩,
        (if up then zp else zm), ?_⟩
      cases up
      · first | rfl | simp [bridgeTileL] | (simp [bridgeTileL]; decide)
      · first | rfl | simp [bridgeTileL] | (simp [bridgeTileL]; decide)

theorem or_shuffle {A S O B : Prop} : (A ∨ (S ∨ (O ∨ B))) ↔ ((A ∨ O) ∨ (S ∨ B)) := by
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | (h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-- **The shear, symbolically, for every label**: a label occurs in the sheared moves iff it occurs
on an erased tile or is a bridge label of a crossing (induction over `shearGoL`). -/
theorem shearGo_all (l : LL) (rest : List MoveL) :
    ∀ (oldPrev sp : MoveL) (a : Option MoveL), sp.2 = stage1 a oldPrev →
      (Occ l (shearGoL oldPrev sp rest) ↔
        OccT l (segT a none (oldPrev :: rest)) ∨ l ∈ bridgeLabs (oldPrev :: rest)) := by
  induction rest with
  | nil =>
      intro oldPrev sp a hsp
      have h1 : shearGoL oldPrev sp [] = [sp] := rfl
      have h2 : segT a none [oldPrev] = [stage1 a oldPrev] := rfl
      have h3 : bridgeLabs [oldPrev] = [] := rfl
      rw [h1, h2, h3, occ_cons_iff, occT_cons_iff, occ_nil_iff, occT_nil_iff, hsp]
      simp only [or_false, List.mem_nil_iff]
  | cons cur rest ih =>
      intro oldPrev sp a hsp
      have hseg : segT a none (oldPrev :: cur :: rest) =
          eraseTile (a, oldPrev, some cur) :: segT (some oldPrev) none (cur :: rest) := rfl
      have hbr : bridgeLabs (oldPrev :: cur :: rest) =
          crossLabs oldPrev cur ++ bridgeLabs (cur :: rest) := rfl
      rw [hseg, hbr, occT_cons_iff, List.mem_append]
      by_cases hu : crossesUpL oldPrev cur = true
      · have hs : shearGoL oldPrev sp (cur :: rest) =
            beforeBridgeL sp (crossedGlueL oldPrev true) true ::
              (bridgeMovesL sp (shiftedL cur) (crossedGlueL oldPrev true) true ++
                shearGoL cur (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev true) true)
                    rest) := by
          simp only [shearGoL, List.cons_append]
          rw [if_pos hu]
        have ht : eraseTile (a, oldPrev, some cur) =
            (beforeBridgeL sp (crossedGlueL oldPrev true) true).2 := by
          show stage2 oldPrev (stage1 a oldPrev) (some cur) = _
          simp only [stage2]
          rw [if_pos hu, before_snd, before_snd, hsp]
        have hi : (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev true) true).2 =
            stage1 (some oldPrev) cur := by
          simp only [stage1]
          rw [if_pos hu]
          rfl
        have hc : crossLabs oldPrev cur = shearOf (crossedGlueL oldPrev true) := by
          unfold crossLabs
          rw [if_pos hu]
        rw [hs, occ_cons_iff, occ_append_iff, ih cur _ (some oldPrev) hi, ht, bridgeMoves_occ, hc]
        exact or_shuffle
      · by_cases hd : crossesDownL oldPrev cur = true
        · have hs : shearGoL oldPrev sp (cur :: rest) =
              beforeBridgeL sp (crossedGlueL oldPrev false) false ::
                (bridgeMovesL sp (shiftedL cur) (crossedGlueL oldPrev false) false ++
                  shearGoL cur (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev false) false)
                    rest) := by
            simp only [shearGoL, List.cons_append]
            rw [if_neg hu, if_pos hd]
          have ht : eraseTile (a, oldPrev, some cur) =
              (beforeBridgeL sp (crossedGlueL oldPrev false) false).2 := by
            show stage2 oldPrev (stage1 a oldPrev) (some cur) = _
            simp only [stage2]
            rw [if_neg hu, if_pos hd, before_snd, before_snd, hsp]
          have hi : (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev false) false).2 =
              stage1 (some oldPrev) cur := by
            simp only [stage1]
            rw [if_neg hu, if_pos hd]
            rfl
          have hc : crossLabs oldPrev cur = shearOf (crossedGlueL oldPrev false) := by
            unfold crossLabs
            rw [if_neg hu, if_pos hd]
          rw [hs, occ_cons_iff, occ_append_iff, ih cur _ (some oldPrev) hi, ht, bridgeMoves_occ, hc]
          exact or_shuffle
        · have hs : shearGoL oldPrev sp (cur :: rest) = sp :: shearGoL cur (shiftedL cur) rest := by
            simp only [shearGoL]
            rw [if_neg hu, if_neg hd]
          have ht : eraseTile (a, oldPrev, some cur) = sp.2 := by
            show stage2 oldPrev (stage1 a oldPrev) (some cur) = _
            simp only [stage2]
            rw [if_neg hu, if_neg hd, hsp]
          have hi : (shiftedL cur).2 = stage1 (some oldPrev) cur := by
            simp only [stage1]
            rw [if_neg hu, if_neg hd]
            rfl
          have hc : crossLabs oldPrev cur = [] := by
            unfold crossLabs
            rw [if_neg hu, if_neg hd]
          rw [hs, occ_cons_iff, ih cur _ (some oldPrev) hi, ht, hc, List.mem_nil_iff, false_or]
          exact or_assoc.symm

theorem shear_all (l : LL) (ms : List MoveL) :
    Occ l (shearMovesL ms) ↔ OccT l (segT none none ms) ∨ l ∈ bridgeLabs ms := by
  cases ms with
  | nil =>
      show Occ l [] ↔ OccT l [] ∨ l ∈ ([] : List LL)
      rw [occ_nil_iff, occT_nil_iff, List.mem_nil_iff, or_false]
  | cons first rest =>
      show Occ l (shearGoL first (shiftedL first) rest) ↔ _
      exact shearGo_all l rest first (shiftedL first) none rfl

theorem occ_labsAll (l : LL) (ms : List MoveL) : Occ l (shearMovesL ms) ↔ l ∈ labsAll ms := by
  rw [shear_all, occT_labs, labsAll, List.mem_append]

theorem census_all_of_check (ms : List MoveL) (L : List LL) (h : censusAll ms L = true) (l : LL) :
    Occ l (shearMovesL ms) ↔ l ∈ L := by
  unfold censusAll at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ha, hb⟩ := h
  rw [occ_labsAll]
  constructor
  · intro hm
    have := List.all_eq_true.mp ha l hm
    simpa using this
  · intro hm
    have := List.all_eq_true.mp hb l hm
    simpa using this

theorem census_all_even_false (l : LL) :
    Occ l (stationL .even false false) ↔ l ∈ stationAllLabs .even false :=
  census_all_of_check (stationPieceL .even false false) _ (by decide +kernel) l

theorem census_all_even_true (l : LL) :
    Occ l (stationL .even true true) ↔ l ∈ stationAllLabs .even true :=
  census_all_of_check (stationPieceL .even true true) _ (by decide +kernel) l

theorem census_all_odd_false (l : LL) :
    Occ l (stationL .odd false false) ↔ l ∈ stationAllLabs .odd false :=
  census_all_of_check (stationPieceL .odd false false) _ (by decide +kernel) l

theorem census_all_odd_true (l : LL) :
    Occ l (stationL .odd true true) ↔ l ∈ stationAllLabs .odd true :=
  census_all_of_check (stationPieceL .odd true true) _ (by decide +kernel) l

/-- **The station census, every label, every shape.** -/
theorem census_all (p : Parity) (b : Bool) (l : LL) :
    Occ l (stationL p b b) ↔ l ∈ stationAllLabs p b := by
  cases p <;> cases b
  exacts [census_all_even_false l, census_all_even_true l, census_all_odd_false l,
    census_all_odd_true l]

end Tile.Construction.Passes.Fup.G4CensusShear



end

-- source: Tile.Construction.Passes.Fup.G4LabCensus
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4LabCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity LL MoveL stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templatesP templates0 stationTiles routeTiles faces bitDep tileBitDep)

open Tile.Construction.Passes.Fup.G4CensusReturn (Occ)

open Tile.Construction.Passes.Fup.G4CensusShear (stationAllLabs census_all)

open Tile.Construction.Passes.Fup.G4CensusRoute (OccR routeLabs routeMoves route_census)

theorem faces_mem {α : Type} (t : PhysicalTile 3 α) (e : Direction 3) : t e ∈ faces t :=
  Stock.dir_cases (fun e => t e ∈ faces t) (by simp [faces]) (by simp [faces]) (by simp [faces])
    (by simp [faces]) (by simp [faces]) (by simp [faces]) e

theorem mem_faces {α : Type} (t : PhysicalTile 3 α) (x : α) : some x ∈ faces t ↔ ∃ e, t e =
    some x := by
  constructor
  · intro h
    simp only [faces, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h | h | h | h
    all_goals first | exact ⟨_, h.symm⟩ | exact ⟨_, h⟩
  · rintro ⟨e, he⟩
    rw [← he]
    exact faces_mem t e

theorem occF_map_faces (x : FLab) (ts : List (PhysicalTile 3 FLab)) :
    OccF x (ts.map faces) ↔ ∃ t ∈ ts, ∃ e, t e = some x := by
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact ⟨t, ht, (mem_faces t x).mp hx⟩
  · rintro ⟨t, ht, hx⟩
    exact ⟨faces t, List.mem_map.mpr ⟨t, ht, rfl⟩, (mem_faces t x).mpr hx⟩

theorem occF_append (x : FLab) (A B : List (List (Option FLab))) :
    OccF x (A ++ B) ↔ OccF x A ∨ OccF x B := by
  constructor
  · rintro ⟨r, hr, hx⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact Or.inl ⟨r, hr, hx⟩
    · exact Or.inr ⟨r, hr, hx⟩
  · rintro (⟨r, hr, hx⟩ | ⟨r, hr, hx⟩)
    · exact ⟨r, List.mem_append.mpr (Or.inl hr), hx⟩
    · exact ⟨r, List.mem_append.mpr (Or.inr hr), hx⟩

theorem relabel_some {α β : Type} (f : α → β) (t : PhysicalTile 3 α) (e : Direction 3) (x : β) :
    Tile.Construction.Passes.Lift.Lift1J.relabel f t e = some x ↔ ∃ l, t e = some l ∧ f l = x := by
  show Option.map f (t e) = some x ↔ _
  cases h : t e with
  | none => simp
  | some l => simp

/-- A label of a station tile is a tagged label of the station. -/
theorem occ_stationTiles (p : Parity) (b : Bool) (x : FLab) :
    (∃ t ∈ stationTiles p b, ∃ e, t e = some x) ↔ ∃ l, Occ l (stationL p b b) ∧ stL p b l = x := by
  unfold stationTiles
  constructor
  · rintro ⟨t, ht, e, he⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    obtain ⟨l, hl, rfl⟩ := (relabel_some _ _ _ _).mp he
    exact ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
  · rintro ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, e, (relabel_some _ _ _ _).mpr ⟨l, hl, rfl⟩⟩

/-- A label of a route tile is a tagged label of the route. -/
theorem occ_routeTiles (p : Parity) (x : FLab) :
    (∃ t ∈ routeTiles p, ∃ e, t e = some x) ↔ ∃ l, OccR l routeMoves ∧ rtL p l = x := by
  unfold routeTiles
  constructor
  · rintro ⟨t, ht, e, he⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    obtain ⟨l, hl, rfl⟩ := (relabel_some _ _ _ _).mp he
    exact ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
  · rintro ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, e, (relabel_some _ _ _ _).mpr ⟨l, hl, rfl⟩⟩

/-- A tile carrying a bit-dependent label is kept by the filter of `templatesP`. -/
theorem tileBitDep_of (t : PhysicalTile 3 FLab) (e : Direction 3) (x : FLab) (he : t e = some x)
    (hx : bitDep x = true) : tileBitDep t = true := by
  unfold tileBitDep
  rw [List.any_eq_true]
  refine ⟨t e, faces_mem t e, ?_⟩
  rw [he]
  exact hx

theorem stL_eq_tag (p : Parity) (b : Bool) (l : LL) :
    stL p b l = .inl (Tile.Construction.Passes.Lift.Lift1J.tag' p
        Tile.Construction.Passes.Fup.TemplateTables.idS b
        Tile.Construction.Passes.Fup.TemplateTables.idS l) := by
  change Sum.inl (Tile.Construction.Passes.Lift.Lift1J.tag' p
      Tile.Construction.Passes.Fup.TemplateTables.idS b
    (Tile.Construction.Passes.Lift.Lft1Control.step Tile.Construction.Passes.Fup.TemplateTables.idS
        b) l) = _
  rw [Tile.Construction.Passes.Fup.IdentityTiles.step_idS]

/-- A label whose shape-`1` tag is not bit-dependent has the same tag in shape `0`. -/
theorem stL_nonDep (p : Parity) (l : LL) (hb : bitDep (stL p true l) = false) :
    stL p false l = stL p true l := by
  rw [stL_eq_tag, stL_eq_tag]
  rw [stL_eq_tag] at hb
  cases l <;> first
    | rfl
    | exact absurd hb (by simp [Tile.Construction.Passes.Lift.Lift1J.tag', bitDep])

/-- A label of station `1` whose tag is not bit-dependent is a label of station `0`. -/
theorem mem_false_of_nonDep (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p true)
    (hb : bitDep (stL p true l) = false) : l ∈ stationAllLabs p false := by
  rw [stL_eq_tag] at hb
  cases l
  case lo nxt n =>
    cases p <;>
      simpa [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
          Tile.Construction.Passes.Fup.G4CensusStation.readerLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.storeLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.returnLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.loLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.guideLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.forkLabs,
        Tile.Construction.Passes.Fup.G4CensusShear.stationShearLabs,
            Tile.Construction.Passes.Fup.G4CensusShear.shearOf] using hl
  case ln e =>
    cases p <;>
      simpa [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
          Tile.Construction.Passes.Fup.G4CensusStation.readerLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.storeLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.returnLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.loLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.guideLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.forkLabs,
        Tile.Construction.Passes.Fup.G4CensusShear.stationShearLabs,
            Tile.Construction.Passes.Fup.G4CensusShear.shearOf] using hl
  case bi =>
    simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.readerLabs]
  case cp =>
    simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.readerLabs]
  case branch c =>
    cases c <;> simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.readerLabs]
  case guide g =>
    cases g <;> simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.guideLabs]
  case reset =>
    simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.forkLabs]
  all_goals exact absurd hb (by simp [Tile.Construction.Passes.Lift.Lift1J.tag', bitDep])

theorem nonDep_sub (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p true)
    (hb : bitDep (stL p true l) = false) :
    ∃ l' ∈ stationAllLabs p false, stL p false l' = stL p true l :=
  ⟨l, mem_false_of_nonDep p l hl hb, stL_nonDep p l hb⟩

theorem mem_flabsP_A (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p false) :
    stL p false l ∈ flabsP p := by
  unfold flabsP
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))

theorem mem_flabsP_B (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p true)
    (hb : bitDep (stL p true l) = true) : stL p true l ∈ flabsP p := by
  unfold flabsP
  exact List.mem_append_left _
    (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hl, rfl⟩, hb⟩))

theorem mem_flabsP_C (p : Parity) (l : LR) (hl : l ∈ routeLabs) : rtL p l ∈ flabsP p := by
  unfold flabsP
  exact List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩)

/-- **The census of the pass-`0` templates of parity `p`.** -/
theorem templates_census (p : Parity) (x : FLab) : OccF x (templatesP p) ↔ x ∈ flabsP p := by
  unfold templatesP
  rw [occF_map_faces]
  constructor
  · rintro ⟨t, ht, e, he⟩
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨l, hl, rfl⟩ := (occ_stationTiles p false x).mp ⟨t, ht, e, he⟩
        exact mem_flabsP_A p l ((census_all p false l).mp hl)
      · obtain ⟨ht, -⟩ := List.mem_filter.mp ht
        obtain ⟨l, hl, rfl⟩ := (occ_stationTiles p true x).mp ⟨t, ht, e, he⟩
        have hl' := (census_all p true l).mp hl
        cases hb : bitDep (stL p true l)
        · obtain ⟨l', hl'', heq⟩ := nonDep_sub p l hl' hb
          rw [← heq]
          exact mem_flabsP_A p l' hl''
        · exact mem_flabsP_B p l hl' hb
    · obtain ⟨l, hl, rfl⟩ := (occ_routeTiles p x).mp ⟨t, ht, e, he⟩
      exact mem_flabsP_C p l ((route_census l).mp hl)
  · intro hx
    unfold flabsP at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        obtain ⟨t, ht, e, he⟩ :=
          (occ_stationTiles p false _).mpr ⟨l, (census_all p false l).mpr hl, rfl⟩
        exact ⟨t, List.mem_append_left _ (List.mem_append_left _ ht), e, he⟩
      · obtain ⟨hx, hb⟩ := List.mem_filter.mp hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        obtain ⟨t, ht, e, he⟩ :=
          (occ_stationTiles p true _).mpr ⟨l, (census_all p true l).mpr hl, rfl⟩
        exact ⟨t, List.mem_append_left _
          (List.mem_append_right _ (List.mem_filter.mpr ⟨ht, tileBitDep_of t e _ he hb⟩)), e, he⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t, ht, e, he⟩ := (occ_routeTiles p _).mpr ⟨l, (route_census l).mpr hl, rfl⟩
      exact ⟨t, List.mem_append_right _ ht, e, he⟩

/-- **The census of all pass-`0` templates.** -/
theorem templates0_census (x : FLab) : OccF x templates0 ↔ x ∈ flabsP .even ++ flabsP .odd := by
  unfold templates0
  rw [occF_append, templates_census, templates_census, List.mem_append]

end Tile.Construction.Passes.Fup.G4LabCensus



end

-- source: Tile.Construction.Passes.Fup.G4Codec
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP templates0_census mem_flabsP_A mem_flabsP_B mem_flabsP_C)

theorem rank1_unrank1 (r h : ℕ) : rank1 (unrank1 r h) h = r := by
  unfold rank1 unrank1
  split_ifs <;> omega

theorem unrank1_ne (r h : ℕ) : unrank1 r h ≠ h := by
  unfold unrank1
  split_ifs <;> omega

theorem unrank1_le (r h t : ℕ) (hr : r < t) (ht : h ≤ t) : unrank1 r h ≤ t := by
  clear ht
  unfold unrank1
  split_ifs <;> omega

theorem rank2_unrank2 (r h1 h2 : ℕ) : rank2 (unrank2 r h1 h2) h1 h2 = r := by
  unfold rank2 unrank2 rank1 unrank1
  split_ifs <;> omega

theorem unrank2_ne1 (r h1 h2 : ℕ) (h12 : h1 < h2) : unrank2 r h1 h2 ≠ h1 := by
  unfold unrank2 unrank1
  split_ifs <;> omega

theorem unrank2_ne2 (r h1 h2 : ℕ) : unrank2 r h1 h2 ≠ h2 := by
  unfold unrank2 unrank1
  split_ifs <;> omega

theorem unrank2_lt (r t h1 h2 : ℕ) (hr : r < t - 2) : unrank2 r h1 h2 < t := by
  unfold unrank2 unrank1
  split_ifs <;> omega

theorem bit_decide (m : ℕ) (hm : m < 2) : bit (decide (m = 1)) = m := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> decide

theorem preBridge_eq (p : Parity) (b : Bool) :
    preBridge p b = nStore p + northTop b + nTerm p + (returnCount p b - 2) := rfl

theorem sizeP_eq (p : Parity) : sizeP p = routeOff p + 224 := by
  cases p <;> decide

/-- The two return holes lie inside the return range, the bridge hole first. -/
theorem holes_lt (p : Parity) (b : Bool) :
    returnBridgeHole p b < returnShearHole p b ∧ returnShearHole p b < returnCount p b ∧
      2 ≤ returnCount p b := by
  cases p <;> cases b <;> decide

theorem northShear_le (b : Bool) : northShear b ≤ northTop b := by
  cases b <;> decide

/-- The sixteen blocks of `routeOf`. -/
theorem route_cases (r : ℕ) :
    r < 12 ∨ (12 ≤ r ∧ r < 41) ∨ (41 ≤ r ∧ r < 85) ∨ (85 ≤ r ∧ r < 129) ∨ (129 ≤ r ∧ r < 178) ∨
      (178 ≤ r ∧ r < 186) ∨ (186 ≤ r ∧ r < 194) ∨ (194 ≤ r ∧ r < 202) ∨ (202 ≤ r ∧ r < 210) ∨
      (210 ≤ r ∧ r < 218) ∨ r = 218 ∨ r = 219 ∨ r = 220 ∨ r = 221 ∨ r = 222 ∨ 223 ≤ r := by
  by_cases h0 : r < 12
  · exact Or.inl h0
  refine Or.inr ?_
  by_cases h1 : r < 41
  · exact Or.inl ⟨by omega, h1⟩
  refine Or.inr ?_
  by_cases h2 : r < 85
  · exact Or.inl ⟨by omega, h2⟩
  refine Or.inr ?_
  by_cases h3 : r < 129
  · exact Or.inl ⟨by omega, h3⟩
  refine Or.inr ?_
  by_cases h4 : r < 178
  · exact Or.inl ⟨by omega, h4⟩
  refine Or.inr ?_
  by_cases h5 : r < 186
  · exact Or.inl ⟨by omega, h5⟩
  refine Or.inr ?_
  by_cases h6 : r < 194
  · exact Or.inl ⟨by omega, h6⟩
  refine Or.inr ?_
  by_cases h7 : r < 202
  · exact Or.inl ⟨by omega, h7⟩
  refine Or.inr ?_
  by_cases h8 : r < 210
  · exact Or.inl ⟨by omega, h8⟩
  refine Or.inr ?_
  by_cases h9 : r < 218
  · exact Or.inl ⟨by omega, h9⟩
  refine Or.inr ?_
  by_cases h10 : r = 218
  · exact Or.inl h10
  refine Or.inr ?_
  by_cases h11 : r = 219
  · exact Or.inl h11
  refine Or.inr ?_
  by_cases h12 : r = 220
  · exact Or.inl h12
  refine Or.inr ?_
  by_cases h13 : r = 221
  · exact Or.inl h13
  refine Or.inr ?_
  by_cases h14 : r = 222
  · exact Or.inl h14
  refine Or.inr ?_
  omega

theorem routeOf_tail (r : ℕ) (h : r < 12) : routeOf r = .tailEdge r := by
  rw [routeOf, if_pos h]

theorem routeOf_west (r : ℕ) (h1 : 12 ≤ r) (h2 : r < 41) : routeOf r = .westEdge (r - 12) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_pos h2]

theorem routeOf_lowerT (r : ℕ) (h1 : 41 ≤ r) (h2 : r < 85) : routeOf r = .lowerEdge true
  (unrank2 (r - 41) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_pos h2]

theorem routeOf_lowerF (r : ℕ) (h1 : 85 ≤ r) (h2 : r < 129) : routeOf r = .lowerEdge false
  (unrank2 (r - 85) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_pos h2]

theorem routeOf_head (r : ℕ) (h1 : 129 ≤ r) (h2 : r < 178) : routeOf r = .headEdge (unrank1 (r -
  129) 11) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_pos h2]

theorem routeOf_shLT10 (r : ℕ) (h1 : 178 ≤ r) (h2 : r < 186) : routeOf r = .shear (.lowerEdge
  true 10) (r - 178) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_pos h2]

theorem routeOf_shLT35 (r : ℕ) (h1 : 186 ≤ r) (h2 : r < 194) : routeOf r = .shear (.lowerEdge
  true 35) (r - 186) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega), if_pos h2]

theorem routeOf_shLF10 (r : ℕ) (h1 : 194 ≤ r) (h2 : r < 202) : routeOf r = .shear (.lowerEdge
  false 10) (r - 194) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_pos h2]

theorem routeOf_shLF35 (r : ℕ) (h1 : 202 ≤ r) (h2 : r < 210) : routeOf r = .shear (.lowerEdge
  false 35) (r - 202) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_pos h2]

theorem routeOf_shH (r : ℕ) (h1 : 210 ≤ r) (h2 : r < 218) : routeOf r = .shear (.headEdge 11) (r
  - 210) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega), if_pos h2]

theorem routeOf_218 (r : ℕ) (h : r = 218) : routeOf r = .lowerStart true := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_pos h]

theorem routeOf_219 (r : ℕ) (h : r = 219) : routeOf r = .lowerStart false := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_pos h]

theorem routeOf_220 (r : ℕ) (h : r = 220) : routeOf r = .tailFork := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega), if_pos h]

theorem routeOf_221 (r : ℕ) (h : r = 221) : routeOf r = .upperStart := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_pos h]

theorem routeOf_222 (r : ℕ) (h : r = 222) : routeOf r = .westArrive := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_pos h]

theorem routeOf_westIn (r : ℕ) (h : 223 ≤ r) : routeOf r = .westIn := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_neg (show ¬ r = 222
      by omega)]

theorem fix_idx (p : Parity) : ∀ k, k < 15 → rdrIdx p (fixOf k) = lo0 p + k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | _ + 15, h => absurd h (by omega)

theorem rdr_idx_of (p : Parity) (r : ℕ) (hr : r < rdrSize p) : rdrIdx p (rdrOf p r) = r := by
  have hs : rdrSize p = lo0 p + 15 + 62 := rfl
  unfold rdrOf
  split_ifs with h1 h2
  · cases p
    · rfl
    · change 3 * r / 3 = r
      omega
  · rw [fix_idx p _ h2]
    omega
  · change lo0 p + 15 + (r - lo0 p - 15) % 62 = r
    omega

theorem store_idx_of (p : Parity) (r : ℕ) (hr : r < nStore p) : storeIdx p (storeOf p r) = r := by
  cases p
  · have h : r < 2 := hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide
  · have h : r < 3 := hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> decide

theorem term_idx_of (p : Parity) (b : Bool) (k : ℕ) (hk : k < nTerm p) :
    prvIdx p b (termOf p k) = nStore p + northTop b + k := by
  cases p
  · have hk' : k < 4 := hk
    change prvIdx .even b (if k < 2 then LL.evenJog (fin2 k) else LL.evenDrop (fin2 (k - 2))) = _
    split_ifs with h
    · change nStore .even + northTop b + k % 2 = _
      omega
    · change nStore .even + northTop b + 2 + (k - 2) % 2 = _
      omega
  · rfl

theorem prv_idx_of (p : Parity) (b : Bool) (r : ℕ) (hr : r < prvSize p b) :
    prvIdx p b (prvOf p b r) = r := by
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  unfold prvOf
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact store_idx_of p r h1
  · change nStore p + rank1 (unrank1 (r - nStore p) (northShear b)) (northShear b) = r
    rw [rank1_unrank1]
    omega
  · rw [term_idx_of p b _ h3]
    omega
  · change nStore p + northTop b + nTerm p + rank2 (unrank2 (r - nStore p - northTop b - nTerm p)
      (returnBridgeHole p b) (returnShearHole p b)) (returnBridgeHole p b) (returnShearHole p b) = r
    rw [rank2_unrank2]
    omega
  · change preBridge p b + 2 * ((r - preBridge p b) / 2 % 2) + bit (decide ((r - preBridge p b)
    % 2 = 1)) = r
    rw [bit_decide ((r - preBridge p b) % 2) (Nat.mod_lt _ (by decide))]
    omega
  · change preBridge p b + 4 + (r - preBridge p b - 4) = r
    omega
  · change preBridge p b + 12 + (r - preBridge p b - 12) = r
    omega

theorem route_idx_of (r : ℕ) (hr : r < 224) : routeIdx (routeOf r) = r := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    rfl
  · rw [routeOf_west r h1 h2]
    change 12 + (r - 12) = r
    omega
  · rw [routeOf_lowerT r h1 h2]
    change 41 + rank2 (unrank2 (r - 41) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_lowerF r h1 h2]
    change 85 + rank2 (unrank2 (r - 85) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_head r h1 h2]
    change 129 + rank1 (unrank1 (r - 129) 11) 11 = r
    rw [rank1_unrank1]
    omega
  · rw [routeOf_shLT10 r h1 h2]
    change 178 + (r - 178) = r
    omega
  · rw [routeOf_shLT35 r h1 h2]
    change 186 + (r - 186) = r
    omega
  · rw [routeOf_shLF10 r h1 h2]
    change 194 + (r - 194) = r
    omega
  · rw [routeOf_shLF35 r h1 h2]
    change 202 + (r - 202) = r
    omega
  · rw [routeOf_shH r h1 h2]
    change 210 + (r - 210) = r
    omega
  · rw [routeOf_218 r h]
    change 218 = r
    omega
  · rw [routeOf_219 r h]
    change 219 = r
    omega
  · rw [routeOf_220 r h]
    change 220 = r
    omega
  · rw [routeOf_221 r h]
    change 221 = r
    omega
  · rw [routeOf_222 r h]
    change 222 = r
    omega
  · rw [routeOf_westIn r h]
    change 223 = r
    omega

theorem enc0_decP (p : Parity) (r : ℕ) (hr : r < sizeP p) : enc0 (decP p r) = baseP p + r := by
  have e1 : prvOff p false = rdrSize p := rfl
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  have hs := sizeP_eq p
  unfold decP
  split_ifs with h1 h2 h3
  · change baseP p + rdrIdx p (rdrOf p r) = baseP p + r
    rw [rdr_idx_of p r h1]
  · change baseP p + (prvOff p false + prvIdx p false (prvOf p false (r - prvOff p false))) =
    baseP p + r
    rw [prv_idx_of p false (r - prvOff p false) (by omega)]
    omega
  · change baseP p + (prvOff p true + prvIdx p true (prvOf p true (r - prvOff p true))) = baseP
      p + r
    rw [prv_idx_of p true (r - prvOff p true) (by omega)]
    omega
  · change baseP p + (routeOff p + routeIdx (routeOf (r - routeOff p))) = baseP p + r
    rw [route_idx_of (r - routeOff p) (by omega)]
    omega

/-- **Every code below `876` encodes back to itself.** -/
theorem enc0_dec0 (n : ℕ) (hn : n < 876) : enc0 (dec0 n) = n := by
  unfold dec0
  split_ifs with h
  · rw [enc0_decP .even n h]
    change 0 + n = n
    omega
  · rw [enc0_decP .odd (n - 433) (by change n - 433 < 443; omega)]
    change 433 + (n - 433) = n
    omega

theorem step_idS (b : Bool) : step idS b = idS := by
  exact Tile.Construction.Passes.Lift.CopyFamily.identity_step b

theorem stL_eq (p : Parity) (b : Bool) (l : LL) : stL p b l = .inl (tag' p idS b idS l) := by
  change Sum.inl (tag' p idS b (step idS b) l) = _
  rw [step_idS]

theorem rtL_ne (p : Parity) (l : LR) (h : l ≠ .resetStart) : rtL p l = .inr (tagR p .D l) := by
  unfold rtL
  rw [if_neg h]

theorem mem_not_one {i a : ℕ} (h : i ≠ a) : i ∉ [a] := by
  intro hm
  rcases List.mem_cons.mp hm with e | hm
  · exact h e
  · exact absurd hm (by simp)

theorem mem_not_two {i a b : ℕ} (h1 : i ≠ a) (h2 : i ≠ b) : i ∉ [a, b] := by
  intro hm
  rcases List.mem_cons.mp hm with e | hm
  · exact h1 e
  · exact mem_not_one h2 hm

theorem rangeBut_mem {n : ℕ} {holes : List ℕ} {i : ℕ} (hi : i < n) (hh : i ∉ holes) :
    i ∈ rangeBut n holes := by
  unfold rangeBut
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩
  show (!holes.contains i) = true
  cases hc : holes.contains i
  · rfl
  · exact absurd (by simpa using hc) hh

theorem mem_sAll_reader (p : Parity) (b : Bool) {l : LL} (h : l ∈ readerLabs b) :
    l ∈ stationAllLabs p b := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h)))))

theorem mem_sAll_store (p : Parity) (b : Bool) {l : LL} (h : l ∈ storeLabs p b) :
    l ∈ stationAllLabs p b := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h)))))

theorem mem_sAll_return (p : Parity) (b : Bool) {l : LL} (h : l ∈ returnLabs p b) :
    l ∈ stationAllLabs p b := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _
    (List.mem_append_right _ h))))

theorem mem_sAll_lo (p : Parity) (b : Bool) {l : LL} (h : l ∈ loLabs p) : l ∈ stationAllLabs p b
  := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

theorem mem_sAll_guide (p : Parity) (b : Bool) {l : LL} (h : l ∈ guideLabs) : l ∈ stationAllLabs
  p b := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem mem_sAll_fork (p : Parity) (b : Bool) {l : LL} (h : l ∈ forkLabs) : l ∈ stationAllLabs p
  b := by
  unfold stationAllLabs stationLabs
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem mem_shearN (p : Parity) (b : Bool) (k : ℕ) (hk : k < 8) :
    LL.shear (.northPath (northShear b)) k ∈ stationAllLabs p b := by
  unfold stationAllLabs stationShearLabs Tile.Construction.Passes.Fup.G4CensusShear.shearOf
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr
    hk, rfl⟩))

theorem mem_shearR (p : Parity) (b : Bool) (k : ℕ) (hk : k < 8) :
    LL.shear (.returnPath (returnShearHole p b)) k ∈ stationAllLabs p b := by
  unfold stationAllLabs stationShearLabs Tile.Construction.Passes.Fup.G4CensusShear.shearOf
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨k,
    List.mem_range.mpr hk, rfl⟩))

theorem mem_guideEdge (p : Parity) (b : Bool) (i : Fin 62) : LL.guide (.edge i) ∈ stationAllLabs
  p b := by
  apply mem_sAll_guide
  unfold guideLabs
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theorem mem_rL_tail {l : LR} (h : l ∈ tailLabs) : l ∈ routeLabs := by
  unfold routeLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

theorem mem_rL_lower (f : Bool) {l : LR} (h : l ∈ lowerLabs f) : l ∈ routeLabs := by
  unfold routeLabs
  cases f
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

theorem mem_rL_west {l : LR} (h : l ∈ westLabs) : l ∈ routeLabs := by
  unfold routeLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem mem_rL_head {l : LR} (h : l ∈ headLabs) : l ∈ routeLabs := by
  unfold routeLabs
  exact List.mem_append_right _ h

/-- A reader-type label of the block: station `0`'s local label `l` tags to it. -/
theorem rdr_in (p : Parity) (l l' : LL) (hl : l ∈ stationAllLabs p false)
    (ht : tag' p idS false idS l = .rdr p idS l') : (.inl (.rdr p idS l') : FLab) ∈ flabsP p := by
  have h := mem_flabsP_A p l hl
  rw [stL_eq, ht] at h
  exact h

/-- A bit-dependent reader label: station `1`'s local label `l` tags to it. -/
theorem rdr_in1 (p : Parity) (l l' : LL) (hl : l ∈ stationAllLabs p true)
    (ht : tag' p idS true idS l = .rdr p idS l') (hb : bitDep (.inl (.rdr p idS l') : FLab) =
      true) :
    (.inl (.rdr p idS l') : FLab) ∈ flabsP p := by
  have hb' : bitDep (stL p true l) = true := by
    rw [stL_eq, ht]
    exact hb
  have h := mem_flabsP_B p l hl hb'
  rw [stL_eq, ht] at h
  exact h

/-- A private label of station `b`. -/
theorem prv_in (p : Parity) (b : Bool) (l : LL) (hl : l ∈ stationAllLabs p b)
    (ht : tag' p idS b idS l = .prv p idS b l) : (.inl (.prv p idS b l) : FLab) ∈ flabsP p := by
  cases b
  · have h := mem_flabsP_A p l hl
    rw [stL_eq, ht] at h
    exact h
  · have hb : bitDep (stL p true l) = true := by
      rw [stL_eq, ht]
      try rfl
    have h := mem_flabsP_B p l hl hb
    rw [stL_eq, ht] at h
    exact h

/-- A route label other than the reset start. -/
theorem rt_in (p : Parity) (l : LR) (hl : l ∈ routeLabs) (hne : l ≠ .resetStart) :
    (.inr (p, .D, l) : FLab) ∈ flabsP p := by
  have h := mem_flabsP_C p l hl
  rw [rtL_ne p l hne] at h
  exact h

theorem lo_mem (p : Parity) (r : ℕ) (h : r < lo0 p) :
    (.inl (.rdr p idS (.lo false (loOf p r))) : FLab) ∈ flabsP p := by
  cases p
  · have h' : r < 4 := h
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
    · exact rdr_in .even (.lo true 0) _ (mem_sAll_lo .even false (by decide)) rfl
    · exact rdr_in .even (.lo true 1) _ (mem_sAll_lo .even false (by decide)) rfl
    · exact rdr_in .even (.lo true 2) _ (mem_sAll_lo .even false (by decide)) rfl
    · exact rdr_in .even (.lo true 3) _ (mem_sAll_fork .even false (by decide)) rfl
  · have h' : r < 2 := h
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact rdr_in .odd (.lo true 0) _ (mem_sAll_lo .odd false (by decide)) rfl
    · exact rdr_in .odd (.lo true 3) _ (mem_sAll_fork .odd false (by decide)) rfl

theorem fix_mem (p : Parity) : ∀ k, k < 15 → (.inl (.rdr p idS (fixOf k)) : FLab) ∈ flabsP p
  | 0, _ => rdr_in p (.ln 0) _ (mem_sAll_reader p false (by decide)) rfl
  | 1, _ => rdr_in p (.ln 1) _ (mem_sAll_reader p false (by decide)) rfl
  | 2, _ => rdr_in p .bi _ (mem_sAll_reader p false (by decide)) rfl
  | 3, _ => rdr_in p .cp _ (mem_sAll_reader p false (by decide)) rfl
  | 4, _ => rdr_in p (.branch false) _ (mem_sAll_reader p false (by decide)) rfl
  | 5, _ => rdr_in p (.branch true) _ (mem_sAll_reader p false (by decide)) rfl
  | 6, _ => rdr_in p (.q false) _ (mem_sAll_reader p false (by decide)) rfl
  | 7, _ => rdr_in1 p (.q true) _ (mem_sAll_reader p true (by decide)) rfl rfl
  | 8, _ => rdr_in p (.d false) _ (mem_sAll_reader p false (by decide)) rfl
  | 9, _ => rdr_in1 p (.d true) _ (mem_sAll_reader p true (by decide)) rfl rfl
  | 10, _ => rdr_in p (.sa false) _ (mem_sAll_reader p false (by decide)) rfl
  | 11, _ => rdr_in1 p (.sa true) _ (mem_sAll_reader p true (by decide)) rfl rfl
  | 12, _ => rdr_in p (.guide .entrance) _
      (mem_sAll_guide p false (by unfold guideLabs; exact List.mem_append_left _ (by decide))) rfl
  | 13, _ => rdr_in p (.guide .fork) _ (mem_sAll_fork p false (by decide)) rfl
  | 14, _ => rdr_in p .reset _ (mem_sAll_fork p false (by decide)) rfl
  | _ + 15, h => absurd h (by omega)

theorem rdr_mem (p : Parity) (r : ℕ) (hr : r < rdrSize p) :
    (.inl (.rdr p idS (rdrOf p r)) : FLab) ∈ flabsP p := by
  clear hr
  unfold rdrOf
  split_ifs with h1 h2
  · exact lo_mem p r h1
  · exact fix_mem p (r - lo0 p) h2
  · exact rdr_in p (.guide (.edge ⟨(r - lo0 p - 15) % 62, Nat.mod_lt _ (by decide)⟩)) _
      (mem_guideEdge p false _) rfl

theorem store_mem (p : Parity) (b : Bool) (r : ℕ) (hr : r < nStore p) :
    LL.store (storeOf p r) ∈ storeLabs p b := by
  unfold storeLabs
  cases p
  · have h : r < 2 := hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by decide)))
  · have h : r < 3 := hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by decide)))

theorem north_mem (p : Parity) (b : Bool) (k : ℕ) (hk : k < northTop b) :
    LL.northPath (unrank1 k (northShear b)) ∈ storeLabs p b := by
  have h1 := unrank1_le k (northShear b) (northTop b) hk (northShear_le b)
  have h2 := unrank1_ne k (northShear b)
  unfold storeLabs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨unrank1 k (northShear b),
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), bne_iff_ne.mpr h2⟩, rfl⟩)))

theorem term_mem (p : Parity) (b : Bool) (k : ℕ) (hk : k < nTerm p) : termOf p k ∈ storeLabs p b
  := by
  unfold storeLabs
  cases p
  · have h : k < 4 := hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
      exact List.mem_append_left _ (List.mem_append_right _ (by decide))
  · have h : k < 5 := hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl |
      rfl <;>
      exact List.mem_append_left _ (List.mem_append_right _ (by decide))

theorem term_tag (p : Parity) (b : Bool) (k : ℕ) :
    tag' p idS b idS (termOf p k) = .prv p idS b (termOf p k) := by
  cases p
  · change tag' .even idS b idS (if k < 2 then LL.evenJog (fin2 k) else LL.evenDrop (fin2 (k -
    2))) =
      .prv .even idS b (if k < 2 then LL.evenJog (fin2 k) else LL.evenDrop (fin2 (k - 2)))
    split_ifs <;> rfl
  · rfl

theorem return_mem (p : Parity) (b : Bool) (k : ℕ) (hk : k < returnCount p b - 2) :
    LL.returnPath (unrank2 k (returnBridgeHole p b) (returnShearHole p b)) ∈ returnLabs p b := by
  obtain ⟨hh1, -, -⟩ := holes_lt p b
  have h1 := unrank2_lt k (returnCount p b) (returnBridgeHole p b) (returnShearHole p b) hk
  have h2 := unrank2_ne1 k (returnBridgeHole p b) (returnShearHole p b) hh1
  have h3 := unrank2_ne2 k (returnBridgeHole p b) (returnShearHole p b)
  unfold returnLabs
  refine List.mem_append_left _ (List.mem_map.mpr ⟨unrank2 k (returnBridgeHole p b)
    (returnShearHole p b),
    List.mem_filter.mpr ⟨List.mem_range.mpr h1, ?_⟩, rfl⟩)
  show (unrank2 k (returnBridgeHole p b) (returnShearHole p b) != returnBridgeHole p b &&
    unrank2 k (returnBridgeHole p b) (returnShearHole p b) != returnShearHole p b) = true
  rw [bne_iff_ne.mpr h2, bne_iff_ne.mpr h3]
  try rfl

theorem bridge_mem (p : Parity) (b : Bool) (x : ℕ) (hx : x < 4) :
    LL.bridge (fin2 (x / 2)) (decide (x % 2 = 1)) ∈ stationAllLabs p b := by
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl
  · exact mem_sAll_store p b (by unfold storeLabs; exact List.mem_append_right _ (by decide))
  · exact mem_sAll_store p b (by unfold storeLabs; exact List.mem_append_right _ (by decide))
  · exact mem_sAll_return p b (by unfold returnLabs; exact List.mem_append_right _ (by decide))
  · exact mem_sAll_return p b (by unfold returnLabs; exact List.mem_append_right _ (by decide))

theorem prv_mem (p : Parity) (b : Bool) (r : ℕ) (hr : r < prvSize p b) :
    (.inl (.prv p idS b (prvOf p b r)) : FLab) ∈ flabsP p := by
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  unfold prvOf
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact prv_in p b _ (mem_sAll_store p b (store_mem p b r h1)) rfl
  · exact prv_in p b _ (mem_sAll_store p b (north_mem p b _ h2)) rfl
  · exact prv_in p b _ (mem_sAll_store p b (term_mem p b _ h3)) (term_tag p b _)
  · exact prv_in p b _ (mem_sAll_return p b (return_mem p b _ (by omega))) rfl
  · exact prv_in p b _ (bridge_mem p b _ h5) rfl
  · exact prv_in p b _ (mem_shearN p b _ h6) rfl
  · exact prv_in p b _ (mem_shearR p b _ (by omega)) rfl

theorem mem_tailFix {l : LR} (h : l ∈ ([.resetStart, .tailFork, .lowerStart true, .upperStart] :
  List LR)) :
    l ∈ routeLabs :=
  mem_rL_tail (by unfold tailLabs; exact List.mem_append_left _ h)

theorem mem_westFix {l : LR} (h : l ∈ ([.westIn, .westArrive, .lowerStart false, .upperStart] :
  List LR)) :
    l ∈ routeLabs :=
  mem_rL_west (by unfold westLabs; exact List.mem_append_left _ h)

theorem mem_tailEdge (i : ℕ) (hi : i < 12) : LR.tailEdge i ∈ routeLabs :=
  mem_rL_tail (by
    unfold tailLabs
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem mem_westEdge (i : ℕ) (hi : i < 29) : LR.westEdge i ∈ routeLabs :=
  mem_rL_west (by
    unfold westLabs
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem mem_lowerEdge (f : Bool) (i : ℕ) (hi : i < 46) (h10 : i ≠ 10) (h35 : i ≠ 35) :
    LR.lowerEdge f i ∈ routeLabs :=
  mem_rL_lower f (by
    unfold lowerLabs
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, rangeBut_mem hi (mem_not_two h10 h35), rfl⟩))))

theorem mem_headEdge (i : ℕ) (hi : i < 50) (h11 : i ≠ 11) : LR.headEdge i ∈ routeLabs :=
  mem_rL_head (by
    unfold headLabs
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, rangeBut_mem hi (mem_not_one h11), rfl⟩)))

theorem mem_shearLower10 (f : Bool) (k : ℕ) (hk : k < 8) : LR.shear (.lowerEdge f 10) k ∈
  routeLabs :=
  mem_rL_lower f (by
    unfold lowerLabs Tile.Construction.Passes.Fup.G4CensusRoute.shearOf
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))

theorem mem_shearLower35 (f : Bool) (k : ℕ) (hk : k < 8) : LR.shear (.lowerEdge f 35) k ∈
  routeLabs :=
  mem_rL_lower f (by
    unfold lowerLabs Tile.Construction.Passes.Fup.G4CensusRoute.shearOf
    exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem mem_shearHead (k : ℕ) (hk : k < 8) : LR.shear (.headEdge 11) k ∈ routeLabs :=
  mem_rL_head (by
    unfold headLabs Tile.Construction.Passes.Fup.G4CensusRoute.shearOf
    exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem route_mem (p : Parity) (r : ℕ) (hr : r < 224) : (.inr (p, .D, routeOf r) : FLab) ∈
  flabsP p := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    exact rt_in p _ (mem_tailEdge r (by omega)) (by intro h; cases h)
  · rw [routeOf_west r h1 h2]
    exact rt_in p _ (mem_westEdge (r - 12) (by omega)) (by intro h; cases h)
  · rw [routeOf_lowerT r h1 h2]
    exact rt_in p _ (mem_lowerEdge true _ (unrank2_lt (r - 41) 46 10 35 (by omega))
      (unrank2_ne1 _ 10 35 (by decide)) (unrank2_ne2 _ 10 35)) (by intro h; cases h)
  · rw [routeOf_lowerF r h1 h2]
    exact rt_in p _ (mem_lowerEdge false _ (unrank2_lt (r - 85) 46 10 35 (by omega))
      (unrank2_ne1 _ 10 35 (by decide)) (unrank2_ne2 _ 10 35)) (by intro h; cases h)
  · rw [routeOf_head r h1 h2]
    exact rt_in p _ (mem_headEdge _ (Nat.lt_succ_of_le (unrank1_le (r - 129) 11 49 (by omega)
      (by decide)))
      (unrank1_ne _ 11)) (by intro h; cases h)
  · rw [routeOf_shLT10 r h1 h2]
    exact rt_in p _ (mem_shearLower10 true _ (by omega)) (by intro h; cases h)
  · rw [routeOf_shLT35 r h1 h2]
    exact rt_in p _ (mem_shearLower35 true _ (by omega)) (by intro h; cases h)
  · rw [routeOf_shLF10 r h1 h2]
    exact rt_in p _ (mem_shearLower10 false _ (by omega)) (by intro h; cases h)
  · rw [routeOf_shLF35 r h1 h2]
    exact rt_in p _ (mem_shearLower35 false _ (by omega)) (by intro h; cases h)
  · rw [routeOf_shH r h1 h2]
    exact rt_in p _ (mem_shearHead _ (by omega)) (by intro h; cases h)
  · rw [routeOf_218 r h]
    exact rt_in p _ (mem_tailFix (by decide)) (by intro h; cases h)
  · rw [routeOf_219 r h]
    exact rt_in p _ (mem_westFix (by decide)) (by intro h; cases h)
  · rw [routeOf_220 r h]
    exact rt_in p _ (mem_tailFix (by decide)) (by intro h; cases h)
  · rw [routeOf_221 r h]
    exact rt_in p _ (mem_tailFix (by decide)) (by intro h; cases h)
  · rw [routeOf_222 r h]
    exact rt_in p _ (mem_westFix (by decide)) (by intro h; cases h)
  · rw [routeOf_westIn r h]
    exact rt_in p _ (mem_westFix (by decide)) (by intro h; cases h)

theorem routeOf_ne_launch (r : ℕ) : routeOf r ≠ .launch := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    intro he
    cases he
  · rw [routeOf_west r h1 h2]
    intro he
    cases he
  · rw [routeOf_lowerT r h1 h2]
    intro he
    cases he
  · rw [routeOf_lowerF r h1 h2]
    intro he
    cases he
  · rw [routeOf_head r h1 h2]
    intro he
    cases he
  · rw [routeOf_shLT10 r h1 h2]
    intro he
    cases he
  · rw [routeOf_shLT35 r h1 h2]
    intro he
    cases he
  · rw [routeOf_shLF10 r h1 h2]
    intro he
    cases he
  · rw [routeOf_shLF35 r h1 h2]
    intro he
    cases he
  · rw [routeOf_shH r h1 h2]
    intro he
    cases he
  · rw [routeOf_218 r h]
    intro he
    cases he
  · rw [routeOf_219 r h]
    intro he
    cases he
  · rw [routeOf_220 r h]
    intro he
    cases he
  · rw [routeOf_221 r h]
    intro he
    cases he
  · rw [routeOf_222 r h]
    intro he
    cases he
  · rw [routeOf_westIn r h]
    intro he
    cases he

theorem isLaunch_inr (p : Parity) (k : RouteKey) (l : LR) (h : l ≠ .launch) :
    isLaunch (.inr (p, k, l)) = false := by
  cases l <;> first | rfl | exact absurd rfl h

/-- **Every slot of a parity block is a census label, not a launch.** -/
theorem decP_mem (p : Parity) (r : ℕ) (hr : r < sizeP p) :
    decP p r ∈ flabsP p ∧ isLaunch (decP p r) = false := by
  have e1 : prvOff p false = rdrSize p := rfl
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  have hs := sizeP_eq p
  unfold decP
  split_ifs with h1 h2 h3
  · exact ⟨rdr_mem p r h1, rfl⟩
  · exact ⟨prv_mem p false _ (by omega), rfl⟩
  · exact ⟨prv_mem p true _ (by omega), rfl⟩
  · exact ⟨route_mem p _ (by omega), isLaunch_inr p .D _ (routeOf_ne_launch _)⟩

/-- **Every `n < 876` is the code of a pass-`0` label.** -/
theorem dec0_spec (n : ℕ) (hn : n < 876) :
    OccF (dec0 n) templates0 ∧ isLaunch (dec0 n) = false ∧ enc0 (dec0 n) = n := by
  have hm : dec0 n ∈ flabsP .even ++ flabsP .odd ∧ isLaunch (dec0 n) = false := by
    unfold dec0
    split_ifs with h
    · obtain ⟨h1, h2⟩ := decP_mem .even n h
      exact ⟨List.mem_append_left _ h1, h2⟩
    · obtain ⟨h1, h2⟩ := decP_mem .odd (n - 433) (by change n - 433 < 443; omega)
      exact ⟨List.mem_append_right _ h1, h2⟩
  exact ⟨(templates0_census _).mpr hm.1, hm.2, enc0_dec0 n hn⟩

theorem enc_pass_lt (j : Fin 9) (x : FLab) (hx : OccF x templates0) (hl : isLaunch x = false) :
    enc (.pass j x) < 7884 := by
  have he := (enc0_spec x hx hl).1
  have hj := j.isLt
  change 876 * j.val + enc0 x < 7884
  omega

theorem dec_enc_pass (j : Fin 9) (x : FLab) (hx : OccF x templates0) (hl : isLaunch x = false) :
    dec (enc (.pass j x)) = .pass j x := by
  have he := (enc0_spec x hx hl).1
  have hj := j.isLt
  have hlt : 876 * j.val + enc0 x < 7884 := by omega
  have h1 : (876 * j.val + enc0 x) / 876 = j.val := by omega
  have h2 : (876 * j.val + enc0 x) % 876 = enc0 x := by omega
  change dec (876 * j.val + enc0 x) = _
  unfold dec
  rw [dif_pos hlt]
  congr 1
  · exact Fin.ext h1
  · rw [h2]
    exact (enc0_spec x hx hl).2

theorem dec_enc_fan (p : Parity) : dec (enc (.fan p)) = .fan p := by
  cases p <;> decide

/-- The four FAN codes are distinct and above the pass codes. -/
theorem enc_fan_lt (p : Parity) : 7884 ≤ enc (.fan p) ∧ enc (.fan p) < 7886 ∧
    7886 ≤ enc (.fanLn p) ∧ enc (.fanLn p) < 7888 := by
  cases p <;> decide

/-- A non-launch label in pass `j` is `pass j` of it. -/
theorem passLab_of (j : Fin 9) (x : FLab) (hl : isLaunch x = false) : passLab j x = .pass j x := by
  rcases x with g | ⟨p, k, l⟩
  · rfl
  · cases l <;> first | rfl | (cases hl)

end Tile.Construction.Passes.Fup.G4Codec



end

-- source: Tile.Construction.Passes.Fup.G4Rows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch passLab_of parityBit enc0_spec)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Length (templates0_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem getD_eq' {α : Type} (L : List α) (s : ℕ) (d : α) : L.getD s d = (L[s]?).getD d := by
  rw [List.getD_eq_getElem?_getD]

theorem getD_of_lt {α : Type} (L : List α) (d : α) (s : ℕ) (h : s < L.length) : L.getD s d =
    L[s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_map_opt {α β : Type} (f : α → β) (L : List (Option α)) (i : ℕ) :
    (L.map (Option.map f)).getD i none = (L.getD i none).map f := by
  rw [getD_eq', getD_eq', List.getElem?_map]
  cases L[i]? with
  | none => rfl
  | some a => rfl

theorem mem_of_getD_some {α : Type} (L : List (Option α)) (i : ℕ) (x : α)
    (h : L.getD i none = some x) :
    some x ∈ L := by
  rw [getD_eq'] at h
  cases hL : L[i]? with
  | none =>
    rw [hL] at h
    simp at h
  | some y =>
    rw [hL, Option.getD_some] at h
    rw [← h]
    exact List.mem_of_getElem? hL

/-- Entry `n i + r` of a `flatMap` of lists of length `n` is entry `r` of block `i`. -/
theorem getElem?_flatMap_const {α β : Type} (n : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = n) :
    ∀ (L : List α) (i r : ℕ), r < n → (L.flatMap f)[n * i + r]? = L[i]?.bind fun a => (f a)[r]?
  | [], _, _, _ => by simp
  | a :: L, 0, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_left (by
          rw [hf, Nat.mul_zero, Nat.zero_add]; exact hr)]
      simp
  | a :: L, i + 1, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.left_distrib]; omega), hf,
        show n * (i + 1) + r - n = n * i + r by rw [Nat.left_distrib]; omega,
        getElem?_flatMap_const n f hf L i r hr]
      simp

theorem finRange9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide +kernel

theorem finRange9_get : ∀ (j : ℕ) (hj : j < 9), (List.finRange 9)[j]? = some ⟨j, hj⟩
  | 0, _ => by rw [finRange9]; rfl
  | 1, _ => by rw [finRange9]; rfl
  | 2, _ => by rw [finRange9]; rfl
  | 3, _ => by rw [finRange9]; rfl
  | 4, _ => by rw [finRange9]; rfl
  | 5, _ => by rw [finRange9]; rfl
  | 6, _ => by rw [finRange9]; rfl
  | 7, _ => by rw [finRange9]; rfl
  | 8, _ => by rw [finRange9]; rfl
  | _ + 9, h => absurd h (by omega)

/-- **The fields of an encoded row are its face codes.** -/
theorem tileRowsG_get? (s : ℕ) (h : s < 7886) :
    tileRowsG[s]? = some ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4, codeG s 5⟩ := by
  have h' : s < stockRowsT.length := by rw [stockRowsT_length]; exact h
  unfold tileRowsG
  rw [List.getElem?_map, List.getElem?_eq_getElem h', ← getD_of_lt stockRowsT [] s h'] <;> rfl

/-- Row `876 j + r` of the FUP rows is template `r` in pass `j`. -/
theorem fupRows_get (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    fupRows[876 * j + r]? = (templates0[r]?).map fun t => t.map (Option.map (passLab ⟨j, hj⟩)) := by
  rw [fupRows_eq, getElem?_flatMap_const 876 passBlock passBlock_length (List.finRange 9) j r hr,
    finRange9_get j hj, Option.bind_some]
  unfold passBlock
  rw [List.getElem?_map]

theorem stockRowsT_pass (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    stockRowsT.getD (876 * j + r) [] = (templates0.getD r []).map
        (Option.map (passLab ⟨j, hj⟩)) := by
  have hlt : 876 * j + r < fupRows.length := by rw [fupRows_length]; omega
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  rw [getD_eq' stockRowsT, getD_eq' templates0, stockRowsT_def, List.getElem?_append_left hlt,
    fupRows_get j hj r hr, List.getElem?_eq_getElem hr'] <;> rfl

/-- **The labels of a pass row**: pass `j` of the template's labels. -/
theorem labG_pass (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) :
    labG (876 * j + r) i = (tlab r i).map (passLab ⟨j, hj⟩) := by
  unfold labG faceAt tlab
  rw [stockRowsT_pass j hj r hr, getD_map_opt]

theorem tlab_occ (r i : ℕ) (hr : r < 876) (x : FLab) (h : tlab r i = some x) :
    OccF x templates0 := by
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  show ∃ row ∈ templates0, some x ∈ row
  refine ⟨templates0.getD r [], ?_, mem_of_getD_some _ i x h⟩
  rw [getD_of_lt templates0 [] r hr']
  exact List.getElem_mem hr'

theorem enc0_lu_lt (q : Parity) : enc0 (luLab q) < 876 := by
  cases q <;> decide +kernel

theorem dec0_lu (q : Parity) : dec0 (enc0 (luLab q)) = luLab q := by
  cases q <;> decide +kernel

end Tile.Construction.Passes.Fup.G4Rows



end

-- source: Tile.Construction.Passes.Fup.G4Faces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Faces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even stationL_length_odd stationBitDep_length_even stationBitDep_length_odd routeTiles_length)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 luLab codeG bucketG getD_of_lt tlab_occ enc0_lu_lt dec0_lu)

theorem templates0_eq : templates0 = allT.map faces := by
  unfold allT
  rw [List.map_append] <;> rfl

theorem len_s0e : (stationTiles .even false).length = 142 := by
  rw [stationTiles_length, stationL_length_even]

theorem len_s0o : (stationTiles .odd false).length = 146 := by
  rw [stationTiles_length, stationL_length_odd]

theorem tilesP_length_even : (tilesP .even).length = 433 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0e, stationBitDep_length_even, routeTiles_length]
    <;> omega

theorem tilesP_length_odd : (tilesP .odd).length = 443 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0o, stationBitDep_length_odd, routeTiles_length]
    <;> omega

theorem allT_length : allT.length = 876 := by
  unfold allT
  rw [List.length_append, tilesP_length_even, tilesP_length_odd] <;> omega

theorem tlab_eq (r i : ℕ) (hr : r < allT.length) : tlab r i = (faces allT[r]).getD i none := by
  unfold tlab
  have h' : r < (allT.map faces).length := by rw [List.length_map]; exact hr
  rw [templates0_eq, getD_of_lt (allT.map faces) [] r h', List.getElem_map]

end Tile.Construction.Passes.Fup.G4Faces



end

-- source: Tile.Construction.Passes.Fup.G4Anchor
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Anchor

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles tileBitDep faces passLab)

open Tile.Construction.Passes.Fup.IdentityTiles (idStationTiles idRouteTiles stationTiles_eq)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 codeG labG faceAt portCode tileRowsG tileRowsG_length tileRowsG_get?)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT allT_length tlab_eq)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

theorem tileRowsG_getElem (s : ℕ) (h : s < tileRowsG.length) :
    tileRowsG[s] = ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4, codeG s 5⟩ := by
  have h1 := tileRowsG_get? s (by rw [tileRowsG_length] at h; exact h)
  rw [List.getElem?_eq_getElem h] at h1
  exact Option.some.inj h1

end Tile.Construction.Passes.Fup.G4Anchor



end

-- source: Tile.Construction.Passes.Fup.G4Contact
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Contact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag dirG Ent ents annotate parentC relabel inLab allShapes recv_in inFace_some dirG_tag_nonpriv stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR dirR EntR annotateR eT eLo eW eH allE luE inLabR recvR_in inFaceR faces_all sub_allE TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL dirFL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 stationTiles routeTiles tileBitDep faces passLab nextLab)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec dec0 isLaunch passLab_of enc_pass_lt dec_enc_pass dec_enc_fan enc_fan_lt dec0_spec)

open Tile.Construction.Passes.Fup.G4Rows (tileRowsG tileRowsG_length codeG labG_pass tlab tlab_occ luLab enc0_lu_lt dec0_lu portCode)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT allT_length tlab_eq)

open Tile.Construction.Passes.Fup.G4Anchor (tileRowsG_getElem)

/-- The direction index is below `6` (local copy of `Tile.Construction.Passes.Fup.Check.idx_lt`,
which stays in the checker module). -/
theorem idx_lt6 : ∀ d : Direction 3, Tile.Construction.Passes.Fup.Check.idx d < 6 := by decide

theorem written_idS (b : Bool) : written idS b = b :=
  Tile.Construction.Passes.Lift.CopyFamily.identity_written b

theorem faceLaw_st (p : Parity) (b : Bool) (g : Ent) (hg : g ∈ ents p b (written idS b)) :
    FaceLaw (relabel (stL p b) g.t) g.ind := by
  have hF : Tile.Construction.Passes.Lift.Lift1J.ShapeFacts p b (written idS b) :=
      allShapes p b (written idS b)
  obtain ⟨hin, hface⟩ := hF.ent g hg
  intro e γ h
  simp only [relabel] at h
  cases hl : g.t e with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some l =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq, stL] at h
    subst h
    constructor
    · intro he
      subst he
      have hl' : l = inLab g := by
        rw [inFace_some hin] at hl
        exact (Option.some.inj hl).symm
      subst hl'
      exact (recv_in p idS b hF g hg).2
    · intro hne
      rcases hface e with hb | hind | ⟨l', hl', hcase⟩
      · rw [hl] at hb; exact absurd hb (by simp)
      · exact absurd hind hne
      · rw [hl] at hl'
        have hll := Option.some.inj hl'
        subst hll
        rcases hcase with ⟨-, n, hn, he, hln⟩ | ⟨hp, he⟩
        · show dirG (tag p idS b l) = e.opposite
          rw [hln, (recv_in p idS b hF n hn).2, he, Direction.opposite_opposite]
        · show dirG (tag p idS b l) = e.opposite
          rw [tag, dirG_tag_nonpriv _ _ _ _ _ hp, he, Direction.opposite_opposite]

theorem dirR_resetStart (p : Parity) : dirR (tagR p .D .resetStart) = ym := by
  cases p <;> decide +kernel

theorem dirFL_rtL (p : Parity) (l : LR) : dirFL (rtL p l) = dirR (tagR p .D l) := by
  unfold rtL
  split_ifs with h
  · subst h
    rw [dirR_resetStart]
    rfl
  · rfl

theorem faceLaw_rt (p : Parity) (g : EntR) (hg : g ∈ allE) :
    FaceLaw (relabel (rtL p) g.t) g.ind := by
  obtain ⟨hin, hface⟩ := faces_all g hg
  intro e γ h
  simp only [relabel] at h
  cases hl : g.t e with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some l =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rw [dirFL_rtL]
    constructor
    · intro he
      subst he
      have hl' : l = inLabR g := by
        rw [inFaceR g hin] at hl
        exact (Option.some.inj hl).symm
      subst hl'
      exact (recvR_in p .D g hg).2
    · intro hne
      rcases hface e with hb | hind | ⟨n, hn, he, hln⟩
      · rw [hl] at hb; exact absurd hb (by simp)
      · exact absurd hind hne
      · rw [hl] at hln
        have hll := Option.some.inj hln
        subst hll
        rw [(recvR_in p .D n hn).2, he, Direction.opposite_opposite]

theorem annotate_t : ∀ (pr : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1J.MoveL),
    (annotate pr L).map Ent.t = L.map Prod.snd
  | _, [] => rfl
  | pr, m :: rest => by
      simp only [annotate, List.map_cons]
      rw [annotate_t _ rest]

theorem annotateR_t : ∀ (pr : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    (annotateR pr L).map EntR.t = L.map Prod.snd
  | _, [] => rfl
  | pr, m :: rest => by
      simp only [annotateR, List.map_cons]
      rw [annotateR_t _ rest]

theorem law_station (p : Parity) (b : Bool) :
    ∀ t ∈ stationTiles p b, ∃ ind, FaceLaw t ind ∧ (t ind).isSome = true := by
  intro t ht
  unfold stationTiles at ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  have hm2 : m.2 ∈ (ents p b (written idS b)).map Ent.t := by
    rw [written_idS, ents, annotate_t]
    exact List.mem_map_of_mem hm
  obtain ⟨g, hg, hgt⟩ := List.mem_map.mp hm2
  have hF : Tile.Construction.Passes.Lift.Lift1J.ShapeFacts p b (written idS b) :=
      allShapes p b (written idS b)
  have hin := (hF.ent g hg).1
  have h1 := faceLaw_st p b g hg
  have h2 : (relabel (stL p b) g.t g.ind).isSome = true := by
    simp only [relabel, inFace_some hin, Option.map_some, Option.isSome_some]
  rw [hgt] at h1 h2
  exact ⟨g.ind, h1, h2⟩

theorem route_entry (m : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : ∃ g ∈ allE, g.t = m.2 := by
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  simp only [List.mem_append] at hm
  rcases hm with (((h | h) | h) | h) | h
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ eT.map EntR.t by rw [eT, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sT g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ (eLo true).map EntR.t by rw [eLo, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sLt g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ eW.map EntR.t by rw [eW, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sW g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ (eLo false).map EntR.t by rw [eLo, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sLf g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ eH.map EntR.t by rw [eH, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sH g hg, e⟩

theorem law_route (p : Parity) : ∀ t ∈ routeTiles p, ∃ ind, FaceLaw t ind ∧ (t ind).isSome =
    true := by
  intro t ht
  unfold routeTiles at ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  obtain ⟨g, hg, hgt⟩ := route_entry m hm
  have h1 := faceLaw_rt p g hg
  have h2 : (relabel (rtL p) g.t g.ind).isSome = true := by
    simp only [relabel, inFaceR g (faces_all g hg).1, Option.map_some, Option.isSome_some]
  rw [hgt] at h1 h2
  exact ⟨g.ind, h1, h2⟩

theorem law_tilesP (p : Parity) : ∀ t ∈ tilesP p, ∃ ind, FaceLaw t ind ∧ (t ind).isSome = true := by
  intro t ht
  unfold tilesP at ht
  rcases List.mem_append.mp ht with h | h
  · rcases List.mem_append.mp h with h | h
    · exact law_station p false t h
    · exact law_station p true t (List.mem_filter.mp h).1
  · exact law_route p t h

/-- **Every template tile obeys the face law, with a nonblank receiving face.** -/
theorem template_law : ∀ t ∈ allT, ∃ ind, FaceLaw t ind ∧ (t ind).isSome = true := by
  intro t ht
  unfold allT at ht
  rcases List.mem_append.mp ht with h | h
  · exact law_tilesP .even t h
  · exact law_tilesP .odd t h

theorem maskL_lu (q : Parity) : maskL (luLab q) = 32 := by
  cases q <;> decide +kernel

/-- A launch is received on `zm` (LIFT_2's LU stand-in `luE`). -/
theorem dirR_launch (p : Parity) (k : RouteKey) : dirR (tagR p k .launch) = zm := by
  have hmem : luE ∈ allE := by
    unfold allE
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have h := (recvR_in p k luE hmem).2
  have hl : inLabR luE = .launch := by decide
  rw [hl] at h
  exact h

theorem maskL_launch (p : Parity) (k : RouteKey) : maskL (.inr (p, k, .launch)) = 32 := by
  have h : dirFL (.inr (p, k, .launch)) = zm := dirR_launch p k
  unfold maskL
  rw [h]
  decide

/-- A pass-`j` label has the mask of its pass-`0` label. -/
theorem maskG_passLab (j : Fin 9) (x : FLab) : maskG (passLab j x) = maskL x := by
  cases hl : isLaunch x with
  | false =>
    rw [passLab_of j x hl]
    rfl
  | true =>
    rcases x with g | ⟨p, k, l⟩
    · cases hl
    · cases l
      all_goals try (first | (cases hl; done) | (simp [isLaunch] at hl; done))
      show maskG (nextLab j p) = maskL (.inr (p, k, .launch))
      rw [maskL_launch p k]
      unfold nextLab
      split
      · exact maskL_lu p.flip
      · rfl

theorem lu_occ (q : Parity) : OccF (luLab q) templates0 := by
  have h := (dec0_spec (enc0 (luLab q)) (enc0_lu_lt q)).1
  rwa [dec0_lu] at h

theorem dec_enc_row (j : Fin 9) (x : FLab) (hx : OccF x templates0) :
    dec (enc (passLab j x)) = passLab j x := by
  cases hl : isLaunch x with
  | false =>
    rw [passLab_of j x hl]
    exact dec_enc_pass j x hx hl
  | true =>
    rcases x with g | ⟨p, k, l⟩
    · cases hl
    · cases l
      all_goals try (first | (cases hl; done) | (simp [isLaunch] at hl; done))
      show dec (enc (nextLab j p)) = nextLab j p
      unfold nextLab
      split
      · exact dec_enc_pass _ _ (lu_occ p.flip) rfl
      · exact dec_enc_fan _

theorem enc_row_lt (j : Fin 9) (x : FLab) (hx : OccF x templates0) : enc (passLab j x) < 7888 := by
  cases hl : isLaunch x with
  | false =>
    rw [passLab_of j x hl]
    have := enc_pass_lt j x hx hl
    omega
  | true =>
    rcases x with g | ⟨p, k, l⟩
    · cases hl
    · cases l
      all_goals try (first | (cases hl; done) | (simp [isLaunch] at hl; done))
      show enc (nextLab j p) < 7888
      unfold nextLab
      split
      next h =>
        have h1 : enc (.pass ⟨j.val + 1, h⟩ (luLab p.flip)) < 7884 :=
          enc_pass_lt ⟨j.val + 1, h⟩ (luLab p.flip) (lu_occ p.flip)
              (rfl : isLaunch (luLab p.flip) = false)
        exact Nat.lt_of_lt_of_le h1 (by decide)
      next =>
        have := (enc_fan_lt p.flip).2.1
        omega

theorem maskOfG_enc (j : Fin 9) (x : FLab) (hx : OccF x templates0) :
    maskOfG (enc (passLab j x)) = maskL x := by
  unfold maskOfG
  rw [if_pos (enc_row_lt j x hx), dec_enc_row j x hx, maskG_passLab j x]

theorem pairFree_pow : ∀ e : ℕ, e < 6 → Tile.Construction.Passes.Fup.Check.pairFree (2 ^ e) = true
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | _ + 6, h => absurd h (by omega)

theorem maskG_pow (y : FupLab) : ∃ e, e < 6 ∧ maskG y = 2 ^ e := by
  cases y with
  | pass j x => exact ⟨Tile.Construction.Passes.Fup.Check.idx (dirFL x).opposite, idx_lt6 _, rfl⟩
  | fan p => exact ⟨5, by decide, rfl⟩
  | fanLn p => exact ⟨1, by decide, rfl⟩

/-- **(C2)**: every mask is one bit, so no two opposite bits. -/
theorem pairFree_maskOfG (c : ℕ) : Tile.Construction.Passes.Fup.Check.pairFree (maskOfG c) =
    true := by
  unfold maskOfG
  split_ifs
  · obtain ⟨e, he, h⟩ := maskG_pow (dec c)
    rw [h]
    exact pairFree_pow e he
  · decide

theorem bit_pow (g : ℕ) : Tile.Construction.Passes.Fup.Check.bit (2 ^ g) g = true := by
  have h : 0 < 2 ^ g := Nat.pow_pos (by decide)
  unfold Tile.Construction.Passes.Fup.Check.bit
  rw [Nat.div_self h] <;> decide

theorem opp_ne : ∀ d : Direction 3, d.opposite ≠ d := by decide

theorem recvAt_iff (t : PhysicalTile 3 FLab) (ind : Direction 3) (hF : FaceLaw t ind)
    (hs : (t ind).isSome = true) (d : Direction 3) : recvAt t d = true ↔ d = ind := by
  unfold recvAt
  cases ht : t d with
  | none =>
    constructor
    · intro h
      cases h
    · intro h
      subst h
      rw [ht] at hs
      cases hs
  | some γ =>
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      by_cases hne : d = ind
      · exact hne
      · have h2 := (hF d γ ht).2 hne
        rw [h2] at h
        exact absurd h (opp_ne d)
    · intro h
      exact (hF d γ ht).1 h

theorem predT_of : ∀ ind : Direction 3,
    (if decide (xm = ind) = true then 0 else if decide (xp = ind) = true then 1
      else if decide (ym = ind) = true then 2 else if decide (yp = ind) = true then 3
      else if decide (zm = ind) = true then 4 else 5) = Tile.Construction.Passes.Fup.Check.idx
          ind := by
  decide

theorem predT_eq (t : PhysicalTile 3 FLab) (ind : Direction 3) (hF : FaceLaw t ind)
    (hs : (t ind).isSome = true) : predT t = Tile.Construction.Passes.Fup.Check.idx ind := by
  have hd : ∀ d, recvAt t d = decide (d = ind) := fun d => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact recvAt_iff t ind hF hs d
  unfold predT
  rw [hd xm, hd xp, hd ym, hd yp, hd zm]
  exact predT_of ind

theorem predT_le (t : PhysicalTile 3 FLab) : predT t ≤ 5 := by
  unfold predT
  split_ifs <;> omega

theorem digitsNat_digit : ∀ (ds : List ℕ) (k : ℕ), (∀ d ∈ ds, d < 8) → k < ds.length →
    digitsNat ds / 8 ^ k % 8 = ds.getD k 0
  | [], _, _, hk => absurd hk (by simp)
  | d :: ds, 0, h, _ => by
      have hd := h d (List.mem_cons_self ..)
      simp only [digitsNat, pow_zero, Nat.div_one, List.getD_cons_zero]
      omega
  | d :: ds, k + 1, h, hk => by
      have hd := h d (List.mem_cons_self ..)
      have ih := digitsNat_digit ds k (fun x hx => h x (List.mem_cons_of_mem _ hx))
          (by simpa using hk)
      rw [List.getD_cons_succ, ← ih]
      simp only [digitsNat]
      have e8 : 8 ^ (k + 1) = 8 * 8 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [e8, ← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem predG_le (k : ℕ) : predG k ≤ 5 := by
  unfold predG
  cases allT[k % 876]? with
  | none => show 0 ≤ 5; omega
  | some t => exact predT_le t

theorem predNatG_digit (k : ℕ) (hk : k < 7884) : predNatG / 8 ^ k % 8 = predG k := by
  unfold predNatG
  have hl : k < ((List.range 7884).map predG).length := by
    rw [List.length_map, List.length_range]
    exact hk
  rw [digitsNat_digit _ k (fun d hd => ?_) hl]
  · rw [Tile.Construction.Passes.Fup.G4Rows.getD_of_lt _ 0 k hl, List.getElem_map,
      List.getElem_range]
  · obtain ⟨k', -, rfl⟩ := List.mem_map.mp hd
    have := predG_le k'
    omega

theorem nth_eq {α : Type} : ∀ (l : List α) (k : ℕ) (hk : k < l.length) (a : α),
    Tile.Construction.Passes.Fup.Check.nth l k a = l[k]
  | [], _, hk, _ => absurd hk (by simp)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, hk, a => by
      simp only [Tile.Construction.Passes.Fup.Check.nth, List.getElem_cons_succ]
      exact nth_eq xs k (by simpa using hk) a

theorem rowsOKG_of_nth : ∀ (m : ℕ) (rs : List Tile.Construction.Passes.Fup.PieceGenerated.TileRow)
    (n : ℕ), m ≤ rs.length →
    (∀ k, k < m → rowOKG (Tile.Construction.Passes.Fup.Check.nth rs k
        Tile.Construction.Passes.Fup.Check.blank) (n / 8 ^ k % 8) = true) →
    rowsOKG m rs n = true
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, hm, _ => absurd hm (by simp)
  | m + 1, r :: rs, n, hm, h => by
      simp only [rowsOKG, Bool.and_eq_true]
      refine ⟨by simpa [Tile.Construction.Passes.Fup.Check.nth] using h 0 (by omega),
          rowsOKG_of_nth m rs (n / 8) (by simpa using hm) ?_⟩
      intro k hk
      have := h (k + 1) (by omega)
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      simpa [Tile.Construction.Passes.Fup.Check.nth] using this

theorem code_mk (c : ℕ → ℕ) (d : Direction 3) :
    Tile.Construction.Passes.Fup.Check.code ⟨c 0, c 1, c 2, c 3, c 4, c 5⟩ d =
        c (Tile.Construction.Passes.Fup.Check.idx d) :=
  Stock.dir_cases (fun d => Tile.Construction.Passes.Fup.Check.code ⟨c 0, c 1, c 2, c 3, c 4, c 5⟩
      d = c (Tile.Construction.Passes.Fup.Check.idx d))
    rfl rfl rfl rfl rfl rfl d

theorem faces_idx (t : PhysicalTile 3 FLab) (d : Direction 3) :
    (faces t).getD (Tile.Construction.Passes.Fup.Check.idx d) none = t d :=
  Stock.dir_cases (fun d => (faces t).getD (Tile.Construction.Passes.Fup.Check.idx d) none = t d)
      rfl rfl rfl rfl rfl rfl d

/-- **(C1) at a stock row**, from its template's face law. -/
theorem rowOKG_row (k : ℕ) (hk : k < 7884) :
    rowOKG (Tile.Construction.Passes.Fup.Check.nth tileRowsG k
        Tile.Construction.Passes.Fup.Check.blank) (predG k) = true := by
  have hr : k % 876 < 876 := Nat.mod_lt _ (by decide)
  have hj : k / 876 < 9 := by omega
  have hk' : 876 * (k / 876) + k % 876 = k := Nat.div_add_mod k 876
  have hl : k % 876 < allT.length := by rw [allT_length]; exact hr
  obtain ⟨ind, hF, hs⟩ := template_law allT[k % 876] (List.getElem_mem hl)
  have hp : predG k = Tile.Construction.Passes.Fup.Check.idx ind := by
    unfold predG
    rw [List.getElem?_eq_getElem hl]
    exact predT_eq _ ind hF hs
  have hlen : k < tileRowsG.length := by rw [tileRowsG_length]; omega
  rw [nth_eq tileRowsG k hlen, tileRowsG_getElem k hlen, hp]
  unfold rowOKG
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨idx_lt6 ind, fun d _ => ?_⟩
  unfold faceOKG
  rw [code_mk (codeG k)]
  have hlab : codeG k (Tile.Construction.Passes.Fup.Check.idx d) =
      portCode ((allT[k % 876] d).map (passLab ⟨k / 876, hj⟩)) := by
    have h1 := labG_pass (k / 876) hj (k % 876) (Tile.Construction.Passes.Fup.Check.idx d) hr
    rw [hk'] at h1
    unfold codeG
    rw [h1, tlab_eq (k % 876) (Tile.Construction.Passes.Fup.Check.idx d) hl, faces_idx]
  rw [hlab]
  cases hγ : allT[k % 876] d with
  | none => simp [portCode]
  | some γ =>
    have hocc : OccF γ templates0 :=
      tlab_occ (k % 876) (Tile.Construction.Passes.Fup.Check.idx d) hr γ
          (by rw [tlab_eq _ _ hl, faces_idx]; exact hγ)
    have hm : maskOfG (enc (passLab ⟨k / 876, hj⟩ γ)) = maskL γ := maskOfG_enc _ γ hocc
    show (enc (passLab ⟨k / 876, hj⟩ γ) + 1 == 0 || Tile.Construction.Passes.Fup.Check.idx d ==
        Tile.Construction.Passes.Fup.Check.idx ind ||
      Tile.Construction.Passes.Fup.Check.bit (maskOfG (enc (passLab ⟨k / 876, hj⟩ γ) + 1 - 1))
          (Tile.Construction.Passes.Fup.Check.idx d)) = true
    rw [Nat.add_sub_cancel, hm]
    by_cases hdi : d = ind
    · subst hdi
      simp
    · have hdir := (hF d γ hγ).2 hdi
      have hb : Tile.Construction.Passes.Fup.Check.bit (maskL γ)
          (Tile.Construction.Passes.Fup.Check.idx d) = true := by
        unfold maskL
        rw [hdir, Direction.opposite_opposite]
        exact bit_pow _
      simp [hb]

/-- **`PassDriverFupContactGen.fupCheck_true'` on the encoded stock.** -/
theorem fupCheckG_true : fupCheckG = true := by
  unfold fupCheckG
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · apply rowsOKG_of_nth 7884 tileRowsG predNatG (by rw [tileRowsG_length]; decide)
    intro k hk
    rw [predNatG_digit k hk]
    exact rowOKG_row k hk
  · rw [List.all_eq_true]
    intro c _
    exact pairFree_maskOfG c

end Tile.Construction.Passes.Fup.G4Contact



end

-- source: Tile.Construction.Passes.Fup.CheckRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.CheckRun

open Tile.Construction.Passes.Fup.Check

/-- The row pass of the checker is the generator's (`faceOK` reads `maskOf = maskOfG`). -/
theorem rowsOK_eq : ∀ (m : Nat) (rs : List Tile.Construction.Passes.Fup.PieceGenerated.TileRow)
    (n : Nat),
    rowsOK m rs n = Tile.Construction.Passes.Fup.G4Contact.rowsOKG m rs n
  | 0, _, _ => rfl
  | m + 1, r :: rs, n => by
      simp only [rowsOK, Tile.Construction.Passes.Fup.G4Contact.rowsOKG, rowsOK_eq m rs (n / 8)]
      all_goals rfl
  | _ + 1, [], _ => rfl

theorem fupCheck_eq : fupCheck = Tile.Construction.Passes.Fup.G4Contact.fupCheckG := by
  unfold fupCheck Tile.Construction.Passes.Fup.G4Contact.fupCheckG
  rw [rowsOK_eq]
  all_goals rfl

/-- **The checker holds.** -/
theorem fupCheck_true_proof : fupCheck = true :=
  fupCheck_eq.trans Tile.Construction.Passes.Fup.G4Contact.fupCheckG_true

end Tile.Construction.Passes.Fup.CheckRun



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fup in
open Tile.Construction.Passes.Fup.CheckRun in
open Tile.Construction.Passes.Fup.Check in
theorem solution :
    fupCheck = true :=
  @Tile.Construction.Passes.Fup.CheckRun.fupCheck_true_proof
end
