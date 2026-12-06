-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection.copy_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:18:26.212709+00:00
-- url     : https://prove2.me/submissions/3b20112d-1153-4b7b-924f-83d62e79c800

import Theorems.hex_1b.hex_c6.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_SourceWord_baseWord_good
import Theorems.hex_f7.hex_95.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_faces_all
import Theorems.hex_20.hex_ec.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_nodup_all
import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp
import Theorems.hex_54.hex_ff.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLft_functional
import Theorems.hex_ec.hex_da.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLft_safe
import Theorems.hex_36.hex_cc.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_SourceWord_paint_routeWord
import Theorems.hex_23.hex_66.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_RouteDomain_RouteFace_not_shear_launch
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.ATAM.GlueLift
section

set_option autoImplicit false

namespace Tile

namespace ATAM

namespace GlueLift

open Tile.Geometry

variable {d : ℕ} {SourceLabel TargetLabel : Type*}

theorem liftTile_injective (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota) :
    Function.Injective (liftTile (d := d) iota) := by
  intro a b h
  funext e
  exact Option.map_injective hiota (congrFun h e)

variable [DecidableEq SourceLabel] [DecidableEq TargetLabel]

end GlueLift

end ATAM

end Tile



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

/-- A prefix admitting no start, followed by a string avoiding the first byte. -/
theorem noStartIn_append {p q pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoStartIn p pat) (hq : NoByte (pat.toByteArray[0]'h0) q) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_right (by omega)]
    intro he
    exact hq _ _ (by simpa using Option.some.inj he)

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Labels.ReplaceChunks
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ReplaceChunks

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Select.StoreSpelling (NoStartIn)

theorem concat_cons (c : String) (cs : List String) : concat (c :: cs) = c ++ concat cs := rfl

theorem concat_nil : concat [] = "" := rfl

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- The bytes between two adjacent split points are the middle chunk. -/
theorem middle_copy (s : Slice) {A c T : String} (h : s.copy = A ++ (c ++ T))
    (h' : s.copy = (A ++ c) ++ T) (hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h') :
    (s.slice (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') hle).copy = c := by
  have hh := slice_concat s s.startPos (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')
    (Slice.Pos.startPos_le _) hle
  rw [Slice.slice_startPos, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend h').copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend h).copy_sliceTo_eq] at hh
  exact (String.append_right_inj A).mp hh

/-- The search certificate from the split point after `A`. -/
theorem steps_exist (pat r : String) (hpat : pat ≠ "") (s : Slice) :
    ∀ (cs : List String) (A : String) (h : s.copy = A ++ concat cs), (∀ c ∈ cs, Chunk pat c) →
      ∃ steps, IsValidSearchFrom pat (Slice.Pos.ofEqAppend h) steps ∧
        output r steps = render pat r cs
  | [], A, h, _ => by
      have he : Slice.Pos.ofEqAppend h = s.endPos :=
        (Slice.Pos.splits_ofEqAppend h).eq_endPos_iff.mpr rfl
      refine ⟨[], ?_, rfl⟩
      rw [he]
      exact .endPos
  | c :: cs, A, h, hc => by
      have h' : s.copy = (A ++ c) ++ concat cs := by
        rw [h, concat_cons, String.append_assoc]
      obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs (A ++ c) h'
        (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      have hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h' := by
        change A.utf8ByteSize ≤ (A ++ c).utf8ByteSize
        simp
      have hmid := middle_copy s h h' hle
      by_cases hcp : c = pat
      · refine ⟨.matched (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .matched ?_ hv, ?_⟩
        · apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
          refine ⟨A, concat cs, ?_, ?_⟩
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h'
        · simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho]
          simp only [render, List.map_cons, concat_cons, if_pos hcp]
      · have hc' : 0 < c.utf8ByteSize ∧ NoStartIn c pat :=
          (hc c (List.mem_cons_self ..)).resolve_left hcp
        have hlt : Slice.Pos.ofEqAppend h < Slice.Pos.ofEqAppend h' := by
          change A.utf8ByteSize < (A ++ c).utf8ByteSize
          simp only [String.utf8ByteSize_append]
          omega
        have key : s.copy.toByteArray = A.toByteArray ++ (c.toByteArray ++
            (concat cs).toByteArray) := by
          rw [h, concat_cons, String.toByteArray_append, String.toByteArray_append]
        refine ⟨.rejected (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .mismatched hlt ?_ hv, ?_⟩
        · intro q hq hq'
          have hq1 : A.toByteArray.size ≤ q.offset.byteIdx := hq
          have hq2 : q.offset.byteIdx < A.toByteArray.size + c.toByteArray.size := by
            have : q.offset.byteIdx < (A ++ c).utf8ByteSize := hq'
            simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
            omega
          apply noMatch_of_noStartIn pat hpat s c _ hc'.2 _ q hq1 hq2
          intro i hi
          rw [key, getElem?_pos (A.toByteArray ++ (c.toByteArray ++ (concat cs).toByteArray)) _
              (by simp only [ByteArray.size_append]; omega),
            getElem?_pos c.toByteArray i hi,
            ByteArray.getElem_append_right (by omega),
            ByteArray.getElem_append_left (by omega)]
          congr 2
          omega
        · have hs : (s.slice! (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')).copy = c := by
            rw [← Slice.slice_eq_slice! (h := hle)]
            exact hmid
          simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho, hs]
          simp only [render, List.map_cons, concat_cons, if_neg hcp]

/-- **Chunkwise replacement.** -/
theorem replace_chunks (pat r : String) (hpat : pat ≠ "") (cs : List String)
    (hcs : ∀ c ∈ cs, Chunk pat c) :
    (concat cs).replace pat r = render pat r cs := by
  let s := (concat cs).toSlice
  have h0 : s.copy = "" ++ concat cs := by
    rw [String.empty_append]
    exact String.copy_toSlice
  obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs "" h0 hcs
  have hst : Slice.Pos.ofEqAppend h0 = s.startPos :=
    (Slice.Pos.splits_ofEqAppend h0).eq_startPos_iff.mpr rfl
  rw [hst] at hv
  rw [replace_of_certificate (concat cs) pat r hpat steps hv, ho]

end Tile.Construction.Labels.ReplaceChunks



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

end Tile.Construction.Select.StoreSpelling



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

/-- Digit prefixes followed by non-digit delimiters split uniquely. -/
theorem split_delim : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, a.isDigit = true) → (∀ a ∈ y, a.isDigit = true) →
    c.isDigit = false → c'.isDigit = false →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      have hb := hy b (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [h.1] at hc
        simp [hc] at hb
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      have ha := hx a (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [← h.1] at hc'
        simp [hc'] at ha
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_delim (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := String.toList_inj.mp (by simpa using h)
  simpa using h'

/-- **Numerals followed by delimiters** (`simp` form). -/
@[simp] theorem toDigits_append_cons (i j : ℕ) (c c' : Char) (r r' : List Char)
    (hc : c.isDigit = false) (hc' : c'.isDigit = false) :
    Nat.toDigits 10 i ++ c :: r = Nat.toDigits 10 j ++ c' :: r' ↔ i = j ∧ c = c' ∧ r = r' := by
  rw [split_delim (digits_isDigit i) (digits_isDigit j) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩; exact ⟨toDigits_inj h, h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

/-- **The last comma before a trailing numeral and `]` splits uniquely.** -/
theorem rsplit_comma {x y : List Char} (i j : ℕ)
    (h : x ++ ',' :: (Nat.toDigits 10 i ++ [']']) = y ++ ',' :: (Nat.toDigits 10 j ++ [']'])) :
    x = y ∧ i = j := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.singleton_append, List.cons_append] at hr
  simp only [List.cons.injEq, true_and] at hr
  have hd : ∀ i : ℕ, ∀ a ∈ (Nat.toDigits 10 i).reverse, a.isDigit = true :=
    fun i a ha => digits_isDigit i a (List.mem_reverse.mp ha)
  have := (split_delim (r := x.reverse) (r' := y.reverse) (c := ',') (c' := ',') (hd i) (hd j)
      (by decide) (by decide)).mp
    (by simpa [List.append_assoc] using hr)
  refine ⟨List.reverse_injective this.2.2, toDigits_inj (List.reverse_injective this.1)⟩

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

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

/-- If literal tags are pairwise prefix-incomparable, two tagged lists that agree carry the
same tag. -/
theorem sepR_of_pairwise {tags : List (List Char)}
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

theorem tagsR_pairwise : tagsR.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeR_lt {l : LR} (hl : Shallow l) : codeR l < tagsR.length := by
  cases l <;> first | exact absurd hl id | (dsimp only [codeR, tagsR]; decide)

/-- Every shallow spelling starts with the head of its constructor. -/
theorem spellR_tag (p : Parity) (k : RouteKey) (l : LR) (hl : Shallow l) :
    ∃ r, (spellR p k l).toList = tagsR[codeR l]'(codeR_lt hl) ++ r := by
  cases l <;> first
    | exact absurd hl id
    | (dsimp only [spellR, spellWR, baseR, tagsR, codeR,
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
        Tile.Construction.Passes.Lift.Lft1Route.nextLaunch,
        Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
        Tile.Construction.Passes.Lift.Lft1Route.keyed,
        Tile.Construction.Passes.Lift.Lft1Route.routeKeyName,
        Tile.Construction.Passes.Lift.Lft1Shear.shearLabel,
        intercalate1, intercalate2, intercalate3, intercalate4]
       (try split) <;> simp <;> exact ⟨_, rfl⟩)

/-- Equal shallow spellings come from the same constructor. -/
theorem codeR_eq {p p' : Parity} {k k' : RouteKey} {l l' : LR} (hl : Shallow l)
    (hl' : Shallow l') (h : (spellR p k l).toList = (spellR p' k' l').toList) :
    codeR l = codeR l' := by
  obtain ⟨r, hr⟩ := spellR_tag p k l hl
  obtain ⟨r', hr'⟩ := spellR_tag p' k' l' hl'
  exact sepR_of_pairwise tagsR_pairwise (codeR_lt hl) (codeR_lt hl') (hr ▸ hr' ▸ h)

theorem shallowR_of_notShear {l : LR} (hl : NotShear l) : Shallow l := by
  cases l <;> first | exact absurd hl id | trivial

/-- The parity letter separates. -/
theorem paritySpell_toList_append_inj (p p' : Parity) (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p).toList ++ r =
      (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p').toList ++ r' ↔ p = p' ∧ r =
          r' := by
  cases p <;> cases p' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell] <;> simp

/-- The key suffix separates. -/
theorem routeKeyName_toList_inj (k k' : RouteKey) :
    (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k).toList =
      (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k').toList ↔ k = k' := by
  cases k <;> cases k' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Route.routeKeyName] <;> simp

theorem routeKeyName_toList_append_inj (k k' : RouteKey) (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k).toList ++ r =
      (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k').toList ++ r' ↔ k = k' ∧ r = r' := by
  cases k <;> cases k' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Route.routeKeyName] <;> simp

/-- The lower-phase word separates. -/
theorem phaseWordR_toList_append_inj (f f' : Bool) (r r' : List Char) :
    (if f then "first" else "middle").toList ++ r =
      (if f' then "first" else "middle").toList ++ r' ↔ f = f' ∧ r = r' := by
  cases f <;> cases f' <;> simp

/-- **Injectivity of the base (non-shear) route spelling.** -/
theorem spellR_inj_base (p p' : Parity) (k k' : RouteKey) (l l' : LR) (hl : NotShear l)
    (hl' : NotShear l')
    (h : (spellR p k l).toList = (spellR p' k' l').toList) : p = p' ∧ k = k' ∧ l = l' := by
  have hc := codeR_eq (shallowR_of_notShear hl) (shallowR_of_notShear hl') h
  rcases l with _ | i | _ | f | ⟨f, i⟩ | _ | i | _ | _ | i | _ | ⟨l, kk⟩ | _ <;>
  rcases l' with _ | i' | _ | f' | ⟨f', i'⟩ | _ | i' | _ | _ | i' | _ | ⟨l', kk'⟩ | _
  case launch.launch =>
    cases p <;> cases p' <;> cases k <;> cases k' <;>
      ((dsimp only [spellR, spellWR, baseR, Tile.Construction.Passes.Lift.Lft1Route.nextLaunch,
          Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell,
          Tile.Construction.Passes.Delay.Control.Parity.flip] at h ⊢) <;>
        simp at h ⊢)
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeR] at hc; omega)
    | ((dsimp only [spellR, spellWR, baseR, Tile.Construction.Passes.Lift.Lft1Route.resetStart,
        Tile.Construction.Passes.Lift.Lft1Route.tailEdge,
        Tile.Construction.Passes.Lift.Lft1Route.tailFork,
        Tile.Construction.Passes.Lift.Lft1Route.lowerStart,
        Tile.Construction.Passes.Lift.Lft1Route.lowerEdge,
        Tile.Construction.Passes.Lift.Lft1Route.westIn,
        Tile.Construction.Passes.Lift.Lft1Route.westEdge,
        Tile.Construction.Passes.Lift.Lft1Route.westArrive,
        Tile.Construction.Passes.Lift.Lft1Route.upperStart,
        Tile.Construction.Passes.Lift.Lft1Route.headEdge,
        Tile.Construction.Passes.Lift.Lft1Route.nextLaunch,
        Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
        Tile.Construction.Passes.Lift.Lft1Route.keyed,
         intercalate1, intercalate2, intercalate3, intercalate4] at h) <;>
       simp (disch := decide) [paritySpell_toList_append_inj, routeKeyName_toList_inj,
         routeKeyName_toList_append_inj, phaseWordR_toList_append_inj] at h ⊢ <;>
       first
         | exact h
         | (simp [h]; done)
         | tauto)

/-- **Injectivity of the route spelling on shallow labels.** -/
theorem spellR_inj (p p' : Parity) (k k' : RouteKey) (l l' : LR) (hl : Shallow l)
    (hl' : Shallow l') (h : spellR p k l = spellR p' k' l') : p = p' ∧ k = k' ∧ l = l' := by
  have h' := congrArg String.toList h
  have hc := codeR_eq hl hl' h'
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨a, i⟩ | _ <;>
  rcases l' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨b, j⟩ | _
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeR] at hc; omega)
    | exact spellR_inj_base p p' k k' _ _ trivial trivial h'
    | (have hs : (spellR p k a).toList ++ ',' :: (Nat.toDigits 10 i ++ [']']) =
          (spellR p' k' b).toList ++ ',' :: (Nat.toDigits 10 j ++ [']']) := by
          dsimp only [spellR, spellWR, Tile.Construction.Passes.Lift.Lft1Shear.shearLabel] at h' ⊢
          simpa using h'
       obtain ⟨hab, rfl⟩ := rsplit_comma i j hs
       obtain ⟨rfl, rfl, rfl⟩ := spellR_inj_base p p' k k' a b hl hl' hab
       exact ⟨rfl, rfl, rfl⟩)

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Lift.Lft1RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR EntR allE eT eLo eW eH annotateR tagR dirR recvR faces_all recvR_in inFaceR inLabR spellR routeR txR TR LoR WR HR luE)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

/-- Every labelled face of a route entry other than its receiving face is `(dirR γ).opposite`. -/
theorem face_outR (p : Parity) (k : RouteKey) (en : EntR) (hen : en ∈ allE) (e : Direction 3)
    (γ : GR) (h : relabel (tagR p k) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirR γ).opposite := by
  obtain ⟨-, hface⟩ := faces_all en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; cases h
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨n, hn, he', hl⟩
    · rw [ht] at hb; cases hb
    · exact absurd hind he
    · rw [ht] at hl
      have hll := Option.some.inj hl
      subst hll
      rw [(recvR_in p k n hn).2]
      exact he'

end Tile.Construction.Passes.Lift.Lft1RouteOrient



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

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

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

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Travel.TrvLabelDir (Char7 NotBr)

/-- Equal shear labels have equal crossed labels. -/
theorem shear_split {x y : String} {k k' : ℕ}
    (h : Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k =
        Tile.Construction.Passes.Lift.Lft1Shear.shearLabel y k') : x = y := by
  have h' := congrArg String.toList h
  have h2 : ("c43-r1-shear[lft,".toList ++ x.toList) ++ ',' :: (Nat.toDigits 10 k ++ [']']) =
      ("c43-r1-shear[lft,".toList ++ y.toList) ++ ',' :: (Nat.toDigits 10 k' ++ [']']) := by
    dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel] at h'
    simpa [] using h'
  have h3 := (Tile.Construction.Passes.Lift.SpellFaithful.rsplit_comma k k' h2).1
  exact String.toList_inj.mp (List.append_cancel_left h3)

end Tile.Construction.Passes.Lift.Lft1LabelDir



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq)

theorem mono {R R' : String → Direction 3 → Prop} (h : ∀ L d, R L d → R' L d)
    {T : PhysicalTile 3 String} {i : Direction 3} (hT : OrientedBy R T i) : OrientedBy R' T i :=
  ⟨fun L hL => h _ _ (hT.1 L hL), fun e L hL he => h _ _ (hT.2 e L hL he)⟩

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

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG recvTile ShapeFacts portSpell)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab inOK isPriv)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe frame_eq roleTile tail0Tile inR inPort)

open Tile.Construction.Travel.TrvLabelDir (RecvDir)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe oriented_fs)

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

end Tile.Construction.Travel.TrvStationInverse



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

theorem NoHot.append {a b : String} (ha : NoHot a) (hb : NoHot b) :
    NoHot (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

/-- This append law requires a clean left piece. It is not an arbitrary
append homomorphism: the whole ~D/~T tokens must stay together. -/
theorem unpaintChars_clean_append (xs tail : List Char)
    (hx : ∀ c ∈ xs, c ≠ 'L' ∧ c ≠ 'T' ∧ c ≠ '~') :
    unpaintChars (xs ++ tail) = xs ++ unpaintChars tail := by
  revert hx
  induction xs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro hx
    have hc := hx c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x ≠ 'L' ∧ x ≠ 'T' ∧ x ≠ '~' :=
      fun x h => hx x (List.mem_cons_of_mem _ h)
    simp only [List.cons_append]
    conv_lhs => unfold unpaintChars
    simp only [if_neg hc.1, if_neg hc.2.1, if_neg hc.2.2]
    rw [ih hcs]

/-- Each complete token can be read before an arbitrary tail. -/
theorem unpaint_atom_append (a : Atom) (ha : GoodAtom a) (tail : List Char) :
    unpaintChars ((atomSpell a).toList ++ tail) =
      (oldAtomSpell a).toList ++ unpaintChars tail := by
  cases a with
  | txt s => exact unpaintChars_clean_append s.toList tail ha
  | state j =>
    rcases j with ⟨j, hj⟩
    interval_cases j <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.passName,
        Tile.Construction.Passes.Lift.CopyFamily.passNumber, unpaintChars,
        show Nat.toDigits 10 2 = ['2'] from rfl,
        show Nat.toDigits 10 3 = ['3'] from rfl]
  | key j =>
    rcases j with ⟨j, hj⟩
    interval_cases j <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.passKey,
        Tile.Construction.Passes.Lift.CopyFamily.passNumber, unpaintChars,
        show Nat.toDigits 10 2 = ['2'] from rfl,
        show Nat.toDigits 10 3 = ['3'] from rfl]
  | mode mu =>
    cases mu <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.modeName,
          unpaintChars]
  | trvHeader mu =>
    cases mu <;> simp [atomSpell, oldAtomSpell, unpaintChars]

theorem unpaint_word_append (w : List Atom) (hw : GoodWord w) (tail : List Char) :
    unpaintChars ((paintWord w).toList ++ tail) =
      (oldWord w).toList ++ unpaintChars tail := by
  revert hw
  induction w with
  | nil => intro _; rfl
  | cons a w ih =>
    intro hw
    have ha : GoodAtom a := hw a (List.mem_cons_self ..)
    have ht : GoodWord w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    change unpaintChars (((atomSpell a ++ paintWord w).toList) ++ tail) =
      (oldAtomSpell a ++ oldWord w).toList ++ unpaintChars tail
    simp only [String.toList_append, List.append_assoc]
    rw [unpaint_atom_append a ha, ih ht]

theorem unpaint_word (w : List Atom) (hw : GoodWord w) :
    unpaint (paintWord w) = oldWord w := by
  have h := unpaint_word_append w hw []
  simp only [List.append_nil, unpaintChars] at h
  exact (congrArg String.ofList h).trans String.ofList_toList

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn noStartIn_of_noByte noStartIn_append noByte_toString)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk replace_chunks concat_cons concat_nil)

theorem ne_of_noStartIn {s pat : String} (hp : 0 < pat.toByteArray.size)
    (h : NoStartIn s pat) : s ≠ pat := by
  rintro rfl
  obtain ⟨k, hk, -, hne⟩ := h 0 hp
  exact hne (by simp)

theorem replace_state (S K S' : String) (w : List Piece) (hw : GoodW w)
    (hS0 : 0 < S.toByteArray.size) (hSb : S.toByteArray[0]'hS0 = 76)
    (hK : 0 < K.utf8ByteSize ∧ NoStartIn K S) :
    (renderW S K w).replace S S' = renderW S' K w := by
  have hSne : S ≠ "" := by rintro rfl; simp at hS0
  have hlit : ∀ s, NoByte 76 s → NoStartIn s S := fun s hs =>
    noStartIn_of_noByte hS0 (by simpa only [hSb] using hs)
  rw [renderW, replace_chunks S S' hSne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | state => simp [pieceStr]
    | key => simp [pieceStr, ne_of_noStartIn hS0 hK.2]
    | txt s =>
      have hs := hw _ hx
      simp only [GoodP] at hs
      simp [pieceStr, ne_of_noStartIn hS0 (hlit s hs.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | state => exact Or.inl rfl
    | key => exact Or.inr hK
    | txt s =>
      have hs := hw _ hx
      exact Or.inr ⟨hs.1, hlit s hs.2.1⟩

theorem replace_key (S K K' : String) (w : List Piece) (hw : GoodW w)
    (hK0 : 0 < K.toByteArray.size) (hKb : K.toByteArray[0]'hK0 = 76)
    (hS : 0 < S.utf8ByteSize ∧ NoStartIn S K) :
    (renderW S K w).replace K K' = renderW S K' w := by
  have hKne : K ≠ "" := by rintro rfl; simp at hK0
  have hlit : ∀ s, NoByte 76 s → NoStartIn s K := fun s hs =>
    noStartIn_of_noByte hK0 (by simpa only [hKb] using hs)
  rw [renderW, replace_chunks K K' hKne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | state => simp [pieceStr, ne_of_noStartIn hK0 hS.2]
    | key => simp [pieceStr]
    | txt s =>
      have hs := hw _ hx
      simp only [GoodP] at hs
      simp [pieceStr, ne_of_noStartIn hK0 (hlit s hs.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | state => exact Or.inr hS
    | key => exact Or.inl rfl
    | txt s =>
      have hs := hw _ hx
      exact Or.inr ⟨hs.1, hlit s hs.2.1⟩

theorem passName_noKey (j : Pass) :
    0 < (Tile.Construction.Passes.Lift.CopyFamily.passName j).utf8ByteSize ∧
      NoStartIn (Tile.Construction.Passes.Lift.CopyFamily.passName j) oldKey := by
  constructor
  · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
    have h : 0 < ("LFT." : String).utf8ByteSize := by decide
    simp only [String.utf8ByteSize_append]
    omega
  · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
    apply noStartIn_append (by decide : 0 < oldKey.toByteArray.size) (by decide)
    exact noByte_toString 76 (by decide) _

theorem copySpell_word (j : Pass) (mu : Mode) (w : List Piece) (hw : GoodW w) :
    Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu (renderW oldState oldKey w) =
      renderW (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w ++
        "~" ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell
    Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell
  change ((renderW oldState oldKey w).replace oldState
      (Tile.Construction.Passes.Lift.CopyFamily.passName j)).replace
    oldKey (Tile.Construction.Passes.Lift.CopyFamily.passKey j) ++ "~" ++
        Tile.Construction.Passes.Lift.CopyFamily.modeName mu = _
  rw [replace_state oldState oldKey (Tile.Construction.Passes.Lift.CopyFamily.passName j) w hw
      (by decide) (by decide) ⟨by decide, by decide⟩,
    replace_key (Tile.Construction.Passes.Lift.CopyFamily.passName j) oldKey
        (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w hw
      (by decide) (by decide) (passName_noKey j)]

theorem Cold.app {a b : String} (ha : Cold a) (hb : Cold b) : Cold (a ++ b) :=
  ⟨NoByte.append ha.1 hb.1, NoHot.append ha.2 hb.2⟩

theorem cold_par (p : Parity) : Cold (paritySpell p) := by
  cases p <;> exact ⟨by decide, by simp [NoHot, paritySpell]⟩

theorem cold_nat (n : Nat) : Cold (toString n) :=
  ⟨noByte_toString 76 (by decide) n, noHot_nat n⟩

theorem cold_ite (c : Prop) [Decidable c] {a b : String}
    (ha : Cold a) (hb : Cold b) : Cold (if c then a else b) := by
  split <;> assumption

theorem pos_left {a b : String} (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  simp only [String.utf8ByteSize_append]
  omega

theorem good_nil : GoodW [] := fun _ h => absurd h List.not_mem_nil

theorem good_cons_key {w : List Piece} (hw : GoodW w) : GoodW (.key :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · trivial
  · exact hw x hx

theorem good_cons_txt {s : String} {w : List Piece}
    (hs : 0 < s.utf8ByteSize) (hc : Cold s) (hw : GoodW w) : GoodW (.txt s :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hs, hc.1, hc.2⟩
  · exact hw x hx

theorem baseR_word (p : Parity) (l : LR) (hne : l ≠ .launch) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p .D l =
        renderW oldState oldKey (routeBaseWord p l) := by
  cases l <;> (try exact (hne rfl).elim) <;>
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.baseR, routeBaseWord, keyedWord,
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
          Tile.Construction.Passes.Lift.Lft1Route.keyed,
      Tile.Construction.Passes.Lift.Lft1Route.routeKeyName, oldKey, renderW, pieceStr, List.map] <;>
    simp only [concat_cons, concat_nil, String.append_empty, String.empty_append,
      String.append_assoc]

theorem routeBaseWord_good (p : Parity) (l : LR) : GoodW (routeBaseWord p l) := by
  cases l <;>
    simp only [routeBaseWord, keyedWord, Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate4] <;> ((
                                                                        repeat (first
                                                                            | exact good_nil
                                                                            | refine good_cons_state ?_
                                                                            | refine good_cons_key ?_
                                                                            | (refine good_cons_txt ?_ ?_ ?_ <;> [(open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (repeat (first | decide | apply pos_left))); (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                                      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                                          first
                                                                                              | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                                                                              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                                                                              | (refine ⟨?_, ?_⟩
                                                                                                 · decide
                                                                                                 · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot]))))); skip]))))

theorem concat_append (u v : List String) : concat (u ++ v) = concat u ++ concat v := by
  induction u with
  | nil => simp only [List.nil_append, concat_nil, String.empty_append]
  | cons s u ih =>
      simp only [List.cons_append, concat_cons, ih, String.append_assoc]

theorem old_append (u v : List Atom) : oldWord (u ++ v) = oldWord u ++ oldWord v := by
  simp only [oldWord, List.map_append, concat_append]

theorem old_txt (s : String) : oldWord [.txt s] = s := by
  simp only [oldWord, List.map, concat_cons, concat_nil, oldAtomSpell, String.append_empty]

theorem old_atoms (j : Pass) (w : List Piece) :
    oldWord (w.map (toAtom j)) = renderW oldState oldKey w := by
  have h : oldAtomSpell ∘ toAtom j = pieceStr oldState oldKey := by
    funext a
    cases a <;> rfl
  simp only [oldWord, renderW, List.map_map, h]

theorem good_append {u v : List Atom} (hu : GoodWord u) (hv : GoodWord v) :
    GoodWord (u ++ v) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hu a) (hv a)

theorem good_txt (s : String) (hs : NoHot s) : GoodWord [.txt s] := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact hs

theorem good_mode (mu : Mode) : GoodWord [.mode mu] := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  trivial

theorem good_atoms (j : Pass) (w : List Piece) (hw : GoodW w) :
    GoodWord (w.map (toAtom j)) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  cases x with
  | state => trivial
  | key => trivial
  | txt s => exact (hw _ hx).2.2

theorem old_copyAtoms (j : Pass) (mu : Mode) (w : List Piece) :
    oldWord (copyAtoms j mu w) = renderW oldState oldKey w := by
  rw [copyAtoms, old_append, old_atoms]
  simp only [oldWord, List.map, concat_cons, concat_nil, oldAtomSpell,
    String.append_empty]

theorem good_copyAtoms (j : Pass) (mu : Mode) (w : List Piece) (hw : GoodW w) :
    GoodWord (copyAtoms j mu w) := good_append (good_atoms j w hw) (good_mode mu)

theorem old_shearWord (w : List Atom) (k : Nat) :
    oldWord (shearWord w k) = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (oldWord w) k := by
  rw [shearWord, old_append, old_append, old_txt, old_txt]
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp only [String.append_assoc]

theorem good_shearWord (w : List Atom) (k : Nat) (hw : GoodWord w) :
    GoodWord (shearWord w k) := by
  have hp : Cold "c43-r1-shear[lft," := by ((
                                               repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                   first
                                                       | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                                       | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                                       | (refine ⟨?_, ?_⟩
                                                          · decide
                                                          · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot])))))
  have ht : Cold ("," ++ toString k ++ "]") := by ((
                                                      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                          first
                                                              | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                                              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                                              | (refine ⟨?_, ?_⟩
                                                                 · decide
                                                                 · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot])))))
  exact good_append (good_append (good_txt _ hp.2) hw) (good_txt _ ht.2)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

theorem good_trvWord (p : Parity) (mu : Mode) : GoodWord (trvWord p mu) := by
  have hp : Cold ("c43-r1-north[north17[base," ++ "lo[" ++ paritySpell p ++ "," ++
      paritySpell p ++ ":k") := by (open Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling in (
                                       repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                           first
                                               | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                               | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                               | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                               | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                               | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                               | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                               | (refine ⟨?_, ?_⟩
                                                  · decide
                                                  · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot])))))
  have ht : Cold ("," ++ toString (3 : Nat) ++ "]" ++ "]]") := by (open Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling in (
                                                                      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                          first
                                                                              | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                                                              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                                                              | (refine ⟨?_, ?_⟩
                                                                                 · decide
                                                                                 · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot])))))
  have hh : GoodWord [.trvHeader mu] := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    trivial
  exact good_append (good_append (good_txt _ hp.2) hh) (good_txt _ ht.2)

theorem good_launchWord (p : Parity) (j : Pass) (mu : Mode) :
    GoodWord (launchWord p j mu) := by
  by_cases hj : j.val = 0
  · simpa only [launchWord, if_pos hj]
      using good_copyAtoms 1 mu _ (baseWord_good p.flip false (.lo false 3))
  · simpa only [launchWord, if_neg hj] using good_trvWord p.flip mu

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

theorem good_routeWord (p : Parity) (j : Pass) (mu : Mode) (l : LR) :
    GoodWord (routeWord p j mu l) := by
  induction l
  case launch => exact good_launchWord p j mu
  case shear l k ih => exact good_shearWord _ _ ih
  case missing => exact good_txt _ (by simp [NoHot])
  all_goals exact good_copyAtoms _ _ _ (routeBaseWord_good _ _)

theorem old_routeWord_noLaunch (p : Parity) (j : Pass) (mu : Mode) (l : LR) :
    NoLaunch l → oldWord (routeWord p j mu l) = Tile.Construction.Passes.Lift.Lift1RouteJ.spellR
        p .D l := by
  induction l
  case launch => intro h; exact h.elim
  case shear l k ih =>
    intro h
    simpa only [routeWord, old_shearWord, Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR] using
      congrArg (fun s => Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s k) (ih h)
  case missing => intro _; exact old_txt _
  all_goals
    intro _
    simp only [routeWord, old_copyAtoms, Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    symm
    apply baseR_word
    intro h
    cases h

theorem noLaunch_of_shallow (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (hne : l ≠ .launch) (hbad : ∀ n, l ≠ .shear .launch n) : NoLaunch l := by
  cases l
  case launch => exact (hne rfl).elim
  case shear a n =>
    change NoLaunch a
    change Tile.Construction.Passes.Lift.SpellFaithful.NotShear a at hl
    cases a
    case launch => exact (hbad n rfl).elim
    case shear a m => exact hl.elim
    case missing => exact hl.elim
    all_goals trivial
  all_goals trivial

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem unpaint_route_nonlaunch (p : Parity) (j : Pass) (mu : Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (hne : l ≠ .launch) (hbad : ∀ n, l ≠ .shear .launch n) :
    unpaint (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l) =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p .D l := by
  rw [← SourceWord.paint_routeWord,
    unpaint_word _ (SourceWord.good_routeWord p j mu l)]
  exact SourceWord.old_routeWord_noLaunch p j mu l
    (SourceWord.noLaunch_of_shallow l hl hne hbad)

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

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem route_oriented (p : Parity) (j : Pass) (mu : Mode)
    (en : EntR) (hen : en ∈ allE) :
    OrientedBy RecvCopy (copyRouteTile p j mu en) en.ind := by
  constructor
  · intro L h
    change (en.t en.ind).map (spellWR (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j
        mu)) =
      some L at h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    have hd := (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en hen).2
    have hil : Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en = l := by
      simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR, hl, Option.getD_some]
    rw [hil] at hd
    exact Or.inr ⟨p, j, mu, l, ⟨en, hen, en.ind, hl⟩, rfl, hd⟩
  · intro e L h he
    change (en.t e).map (spellWR (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)) =
      some L at h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := Tile.Construction.Passes.Lift.Lft1RouteOrient.face_outR p .D en hen e (p, .D, l)
      (by simp only [relabel, hl, Option.map_some, Tile.Construction.Passes.Lift.Lift1RouteJ.tagR])
          he
    refine Or.inr ⟨p, j, mu, l, ⟨en, hen, e, hl⟩, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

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

theorem key_prefix {j j' : Pass} {tail tail' : List Char}
    (h : (passKey j).toList ++ tail = (passKey j').toList ++ tail') : j = j' := by
  fin_cases j <;> fin_cases j' <;>
    simp [passKey, Tile.Construction.Passes.Lift.CopyFamily.passNumber,
      show Nat.toDigits 10 2 = ['2'] from rfl,
      show Nat.toDigits 10 3 = ['3'] from rfl] at h ⊢

theorem mode_inj {j : Pass} {mu mu' : Mode} {s : String}
    (h : Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu s =
        Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu' s) :
    mu = mu' := by
  have h := congrArg String.toList h
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell] at h
  simp only [String.toList_append, List.append_assoc, List.append_cancel_left_eq] at h
  cases mu <;> cases mu' <;> simp [Tile.Construction.Passes.Lift.CopyFamily.modeName] at h ⊢

theorem route_base_pass (p : Parity) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (notShear : ∀ a k, l ≠ .shear a k) (notMissing : l ≠ .missing)
    (notLaunch : l ≠ .launch) {j j' : Pass} {mu mu' : Mode}
    (h : Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p .D l) =
      Tile.Construction.Passes.Lift.CopyFamily.copySpell j' mu'
          (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p .D l)) : j = j' := by
  simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.baseR_word p l notLaunch] at h
  rw [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.copySpell_word j mu _
    (Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.routeBaseWord_good p l),
    Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.copySpell_word j' mu' _
    (Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.routeBaseWord_good p l)] at h
  cases l
  case shear a k => exact (notShear a k rfl).elim
  case missing => exact (notMissing rfl).elim
  case launch => exact (notLaunch rfl).elim
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.routeBaseWord,
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.keyedWord,
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.renderW,
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.pieceStr, List.map,
      Tile.Construction.Labels.ReplaceChunks.concat_cons,
          Tile.Construction.Labels.ReplaceChunks.concat_nil] at h
    have h := congrArg String.toList h
    simp only [String.toList_append, List.append_assoc, String.toList_empty,
      List.append_nil, List.append_cancel_left_eq] at h
    exact key_prefix h

theorem route_local_inj (p : Parity) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l)
    {j j' : Pass} {mu mu' : Mode}
    (h : Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j' mu') l) :
    j = j' ∧ mu = mu' := by
  induction l
  case shear a k ih =>
    have sa : Tile.Construction.Passes.Lift.SpellFaithful.Shallow a := by
      cases a <;> simp_all [Tile.Construction.Passes.Lift.SpellFaithful.Shallow,
          Tile.Construction.Passes.Lift.SpellFaithful.NotShear]
    exact ih sa noLaunch (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_split h)
  case missing => exact shallow.elim
  case launch => exact noLaunch.elim
  all_goals
    change Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu _ =
        Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j' mu' _ at h
    rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase_ne _ _ _ _ (by intro h; cases h),
      Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase_ne _ _ _ _ (by intro h; cases h)] at h
    have same := route_base_pass p _ (by intros; intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) h
    subst j'
    exact ⟨rfl, mode_inj h⟩

/-- The original non-launch route labels retain their actual parity, pass,
mode and local port. Actual source support excludes shear-of-launch. -/
theorem route_inj {p p' : Parity} {l l' : Tile.Construction.Passes.Lift.Lift1RouteJ.LR}
    (hl : Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace l)
    (hl' : Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace l')
    (notLaunch : l ≠ .launch) (notLaunch' : l' ≠ .launch)
    {j j' : Pass} {mu mu' : Mode}
    (h : Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p' j' mu') l') :
    p = p' ∧ j = j' ∧ mu = mu' ∧ l = l' := by
  have sl := Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow hl
  have sl' := Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow hl'
  have bad : ∀ n, l ≠ .shear .launch n := by
    intro n eq
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.RouteFace_not_shear_launch n
        (eq ▸ hl)
  have bad' : ∀ n, l' ≠ .shear .launch n := by
    intro n eq
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.RouteFace_not_shear_launch n
        (eq ▸ hl')
  have old : Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p .D l =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p' .D l' := by
    have eq := congrArg Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint h
    simpa only [Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint_route_nonlaunch p j mu l sl
        notLaunch bad,
      Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint_route_nonlaunch p' j' mu' l' sl'
          notLaunch' bad'] using eq
  obtain ⟨sameP, _, sameL⟩ := Tile.Construction.Passes.Lift.SpellFaithful.spellR_inj p p' .D .D l l'
      sl sl' old
  subst p'
  subst l'
  have noLaunch := Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.noLaunch_of_shallow l sl
      notLaunch bad
  obtain ⟨sameJ, sameM⟩ := route_local_inj p l sl noLaunch h
  exact ⟨rfl, sameJ, sameM, rfl⟩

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

open Tile.Construction.Family.FOrientCore (OrientedBy mono)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft recvLft_functional recvLft_safe)

theorem actual_sub_all : ∀ en ∈ SourceMembership.actualE, en ∈
    Tile.Construction.Passes.Lift.Lift1RouteJ.allE := by
  intro en member
  have eq : Tile.Construction.Passes.Lift.Lift1RouteJ.allE = SourceMembership.actualE ++
      [Tile.Construction.Passes.Lift.Lift1RouteJ.luE] := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.allE, SourceMembership.actualE,
        List.append_assoc]
  rw [eq]
  exact List.mem_append_left _ member

theorem actual_no_launch (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) : Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR
        en ≠ .launch := by
  have nd := Tile.Construction.Passes.Lift.Lift1RouteJ.nodup_all
  have eq : Tile.Construction.Passes.Lift.Lift1RouteJ.allE = SourceMembership.actualE ++
      [Tile.Construction.Passes.Lift.Lift1RouteJ.luE] := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.allE, SourceMembership.actualE,
        List.append_assoc]
  rw [eq, List.map_append, List.map_singleton] at nd
  intro same
  have separate := (List.nodup_append.mp nd).2.2
  exact separate _ (List.mem_map_of_mem hen) _ (List.mem_singleton_self _)
    (by change Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en = .launch; exact same)

theorem route_face (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.allE) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) :=
  ⟨en, hen, en.ind, Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en hen).1⟩

/-- Full coloured recovery between original emitted route entries.
The original unique-input proof discharges launch exclusion internally. -/
theorem copy_route_proof
    (p p' : Parity) (j j' : Pass) (mu mu' : Mode)
    (en en' : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) (hen' : en' ∈ SourceMembership.actualE)
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' (copyRouteTile p' j' mu' en') (rot f en.ind) =
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)))) :
    f' = f ∧ p = p' ∧ j = j' ∧ mu = mu' ∧
      Tile.Construction.Frames.Frozen.tile f' (copyRouteTile p' j' mu' en') =
        Tile.Construction.Frames.Frozen.tile f (copyRouteTile p j mu en) := by
  have he := actual_sub_all en hen
  have he' := actual_sub_all en' hen'
  have query : RecvLft (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
      (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)) en.ind :=
    Or.inr (Or.inr ⟨p, j, mu, _, route_face en he, rfl,
      (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en he).2⟩)
  have oriented : OrientedBy RecvLft (copyRouteTile p' j' mu' en') en'.ind :=
    mono (fun _ _ h => Or.inr h) (Tile.Construction.Passes.Lift.LftCopyGrammar.route_oriented p' j'
        mu' en' he')
  obtain ⟨sameF, _, incoming⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    recvLft_functional recvLft_safe oriented _ en.ind query f f' face
  have labelEq : Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
      (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p' j' mu')
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en') := by
    apply Option.some.inj
    simpa only [copyRouteTile, relabel,
      Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en'
          (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en' he').1,
          Option.map_some] using incoming.symm
  obtain ⟨sameP, sameJ, sameM, sameL⟩ := Colour.route_inj
    (route_face en he) (route_face en' he') (actual_no_launch en hen)
    (actual_no_launch en' hen') labelEq
  refine ⟨sameF, sameP, sameJ, sameM, ?_⟩
  subst f'
  subst p'
  subst j'
  subst mu'
  have tagged := congrArg (fun l => Tile.Construction.Passes.Lift.Lift1RouteJ.recvR
      (Tile.Construction.Passes.Lift.Lift1RouteJ.tagR p .D l)) sameL
  rw [(Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en he).1,
    (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en' he').1] at tagged
  have native : en.t = en'.t := by
    apply GlueLift.liftTile_injective (Tile.Construction.Passes.Lift.Lift1RouteJ.tagR p .D)
        (fun a b h => ?_)
      (Option.some.inj tagged)
    exact congrArg (fun x => x.2.2) h
  apply congrArg (Tile.Construction.Frames.Frozen.tile f)
  exact congrArg (relabel (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
      (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu))) native.symm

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

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple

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

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft recvLft_functional recvLft_safe)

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

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P blk GoodRoute mem_dirs)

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
open Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection in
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
theorem solution :
    ∀ (p p' : Parity) (j j' : Pass) (mu mu' : Mode)
    (en en' : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) (hen' : en' ∈ SourceMembership.actualE)
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' (copyRouteTile p' j' mu' en') (rot f en.ind) =
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)))),
    f' = f ∧ p = p' ∧ j = j' ∧ mu = mu' ∧
      Tile.Construction.Frames.Frozen.tile f' (copyRouteTile p' j' mu' en') =
        Tile.Construction.Frames.Frozen.tile f (copyRouteTile p j mu en) :=
  @Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection.copy_route_proof
end
