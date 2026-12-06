-- Prove2me | solution 1 for Tile.Construction.Invariant.CleanRoot.finite_clean_and_root_ownership
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:13:51.792486+00:00
-- url     : https://prove2.me/submissions/3f667c7b-aabc-4ed2-9406-d09d4b30de0e

import Theorems.hex_56.hex_84.Thm_Tile_Construction_Passes_Cbp_TakeExclusion_nsTile_keyed
import Theorems.hex_b6.hex_75.Thm_Tile_Construction_Passes_Cbp_TakeExclusion_keyed_not_takePrime
import Definitions.hex_6e.hex_7e.Def_Tile_Construction_Passes_Lift_Lift1StationShear
import Definitions.hex_79.hex_20.Def_Tile_Construction_Passes_Fup_SeamTables
import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Theorems.hex_89.hex_40.Thm_Tile_Construction_Passes_Cbp_TakeExclusion_head_not_takePrime
import Theorems.hex_8f.hex_eb.Thm_Tile_Construction_Take_Classification_outgoing_excl
import Theorems.hex_53.hex_29.Thm_Tile_Construction_Take_Classification_receiver_excl
import Theorems.hex_0b.hex_63.Thm_Tile_Construction_Take_Classification_dispatch_excl
import Definitions.hex_93.hex_33.Def_Tile_Construction_Take_Last
import Definitions.hex_45.hex_5f.Def_Tile_Construction_Select_ReadCover_grp
import Definitions.hex_a6.hex_0b.Def_Tile_Construction_Return_RetSep
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
import Theorems.hex_a5.hex_b7.Thm_Tile_Construction_Dispatch_Cube_registrationEnvelope_of_outgoing
import Theorems.hex_42.hex_50.Thm_Tile_Construction_Intake_ReceiverCube_receiverCube
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

theorem Covers.append {L M : List Pt} {S T : List (Pt × Pt)} (hL : Covers L S)
    (hM : Covers M T) : Covers (L ++ M) (S ++ T) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨bx, hbx, h⟩ := hL q hq
    exact ⟨bx, List.mem_append_left _ hbx, h⟩
  · obtain ⟨bx, hbx, h⟩ := hM q hq
    exact ⟨bx, List.mem_append_right _ hbx, h⟩

theorem covers_single (e : Pt) : Covers [e] [(e, e)] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨(e, e), List.mem_singleton_self _, inBox_self e⟩

end Tile.Geometry.Segments



end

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

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- A property proved for arbitrary descriptor constructors holds at the
actual absolute lookup index. This gives exact preimage bounds when a
distinguished descriptor constructor exists only at its prescribed index. -/
theorem lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).get? i = some x) : P (lo + i) x := by
  induction t generalizing i with
  | leaf => simp [render, IndexTree.T.get?] at h
  | @node lo nl nr l v r hl hr =>
      simp only [render, IndexTree.T.get?, render_size] at h
      split_ifs at h with hlt heq
      · exact hl h
      · have hx : f (lo + nl) v = x := Option.some.inj h
        subst x
        simpa only [heq] using hf (lo + nl) v
      · have hp := hr h
        have hi : lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hp

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

/-- Transfer a constructor property through the actual public array
representation, retaining the absolute ordinal of the lookup. -/
theorem array_lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).toList.toArray[i]? = some x) : P (lo + i) x := by
  rw [array_lookup_eq] at h
  exact lookup_property f P hf t h

end LocatedTree

end Tile.Checker



end

-- source: Tile.Geometry.SegmentCorners
section

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

/-- A cell of a half-open segment between two points of a region lies in the region. -/
theorem axisSegment_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {a b q : Pt}
    (ha : InReg x0 x1 y0 y1 z0 z1 a) (hb : InReg x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : InReg x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Segments.axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨le_trans (le_min a1 b1) h1, le_trans h2 (max_le a2 b2),
    le_trans (le_min a3 b3) h3, le_trans h4 (max_le a4 b4),
    le_trans (le_min a5 b5) h5, le_trans h6 (max_le a6 b6)⟩

theorem polyFrom_inReg {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (a : Pt) (cs : List Pt), InReg x0 x1 y0 y1 z0 z1 a →
      (∀ c ∈ cs, InReg x0 x1 y0 y1 z0 z1 c) → ∀ q ∈ polyFrom a cs, InReg x0 x1 y0 y1 z0 z1 q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact axisSegment_inReg ha hc hq
    · exact polyFrom_inReg c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A polyline lies in every region that holds its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  cases xs with
  | nil => simp [polyline] at hq
  | cons a rest =>
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h q List.mem_cons_self
    · exact polyFrom_inReg a rest (h a List.mem_cons_self)
        (fun d hd => h d (List.mem_cons_of_mem _ hd)) q hq

end Tile.Geometry.SegmentCorners



end

-- source: Tile.Geometry.Shear
section

set_option autoImplicit false

namespace Tile.Geometry.Shear

open Tile.Geometry.Segments

theorem mem_shearBoxes {S : List (Pt × Pt)} {bx b : Pt × Pt} (hbx : bx ∈ S)
    (hb : b ∈ lowB bx ++ upB bx ++ brB bx) : b ∈ shearBoxes S :=
  List.mem_flatMap.mpr ⟨bx, hbx, hb⟩

/-- A shifted cell of a box lies in its lower or upper part. -/
theorem shP_mem {bx : Pt × Pt} {q : Pt} (h : InBox bx.1 bx.2 q) :
    ∃ b ∈ lowB bx ++ upB bx ++ brB bx, InBox b.1 b.2 (shP q) := by
  unfold InBox at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  by_cases hy : 13 ≤ q.2.1
  · have hc : 13 ≤ max bx.1.2.1 bx.2.2.1 := by omega
    refine ⟨((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 13, min bx.1.2.2 bx.2.2.2 + 7),
      (max bx.1.1 bx.2.1, max bx.1.2.1 bx.2.2.1, max bx.1.2.2 bx.2.2.2 + 7)), ?_, ?_⟩
    · simp [upB, hc]
    · simp only [InBox, shP, if_pos hy]
      omega
  · have hc : min bx.1.2.1 bx.2.2.1 ≤ 12 := by omega
    refine ⟨((min bx.1.1 bx.2.1, min bx.1.2.1 bx.2.2.1, min bx.1.2.2 bx.2.2.2),
      (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 12, max bx.1.2.2 bx.2.2.2)), ?_, ?_⟩
    · simp [lowB, hc]
    · simp only [InBox, shP, if_neg hy]
      omega

/-- A bridge cell at the cell `q` of a box (`q` on row `12` or `13`, `z` within `7` above `q`)
lies in the bridge region of the box. -/
theorem bridge_mem {bx : Pt × Pt} {q c : Pt} (h : InBox bx.1 bx.2 q)
    (hy : q.2.1 = 12 ∨ q.2.1 = 13) (hx : c.1 = q.1) (hcy : c.2.1 = q.2.1)
    (hz : q.2.2 ≤ c.2.2 ∧ c.2.2 ≤ q.2.2 + 7) :
    ∃ b ∈ lowB bx ++ upB bx ++ brB bx, InBox b.1 b.2 c := by
  unfold InBox at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc : min bx.1.2.1 bx.2.2.1 ≤ 13 ∧ 12 ≤ max bx.1.2.1 bx.2.2.1 := by omega
  refine ⟨((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 12, min bx.1.2.2 bx.2.2.2),
    (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 13, max bx.1.2.2 bx.2.2.2 + 7)), ?_, ?_⟩
  · simp [brB, hc]
  · simp only [InBox]
    omega

/-- The bridge cells of an upward crossing at `cur` (from `prev`, `prev.z = cur.z`). -/
theorem bridge_up_cells {prev cur c : Pt} (hp : prev.2.1 < 13) (hz : prev.2.2 = cur.2.2)
    (hc : c ∈ bridge (shP prev) (shP cur) true) :
    c.1 = cur.1 ∧ c.2.1 = cur.2.1 ∧ cur.2.2 ≤ c.2.2 ∧ c.2.2 ≤ cur.2.2 + 7 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  have hk := k.isLt
  have hp' : ¬ 13 ≤ prev.2.1 := by omega
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [shP, hp'] <;> omega

/-- The bridge cells of a downward crossing at `cur` (from `prev`, `prev.z = cur.z`). -/
theorem bridge_down_cells {prev cur c : Pt} (hp : 13 ≤ prev.2.1) (hz : prev.2.2 = cur.2.2)
    (hc : c ∈ bridge (shP prev) (shP cur) false) :
    c.1 = cur.1 ∧ c.2.1 = cur.2.1 ∧ cur.2.2 ≤ c.2.2 ∧ c.2.2 ≤ cur.2.2 + 7 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  have hk := k.isLt
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [shP, hp] <;> omega

/-- The shear after a covered cell `prev`, along a path whose crossings are unit `y`-steps. -/
theorem covers_shearGo (S : List (Pt × Pt)) :
    ∀ (rest : List Pt) (prev : Pt), List.IsChain Step (prev :: rest) →
      (∀ q ∈ prev :: rest, ∃ bx ∈ S, InBox bx.1 bx.2 q) →
      Covers (shearGo prev (shP prev) rest) (shearBoxes S)
  | [], prev, _, hS => by
    intro c hc
    simp only [shearGo, List.mem_singleton] at hc
    subst hc
    obtain ⟨bx, hbx, hin⟩ := hS prev (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨b, hb, hb'⟩ := shP_mem hin
    exact ⟨b, mem_shearBoxes hbx hb, hb'⟩
  | cur :: rest, prev, hch, hS => by
    obtain ⟨hstep, hrest⟩ := List.isChain_cons_cons.mp hch
    have ih := covers_shearGo S rest cur hrest
      (fun q hq => hS q (List.mem_cons.mpr (Or.inr hq)))
    have hprev : ∃ b ∈ shearBoxes S, InBox b.1 b.2 (shP prev) := by
      obtain ⟨bx, hbx, hin⟩ := hS prev (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨b, hb, hb'⟩ := shP_mem hin
      exact ⟨b, mem_shearBoxes hbx hb, hb'⟩
    obtain ⟨bc, hbc, hinc⟩ :=
      hS cur (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
    intro c hc
    unfold shearGo at hc
    by_cases hu : crossUp prev cur = true
    · rw [if_pos hu, List.mem_append, List.mem_cons] at hc
      obtain ⟨-, hz, hy⟩ := hstep.1 hu
      rcases hc with (hc | hc) | hc
      · subst hc; exact hprev
      · have hp : prev.2.1 < 13 := by
          simp only [crossUp, decide_eq_true_eq] at hu
          exact hu.1
        obtain ⟨e1, e2, e3, e4⟩ := bridge_up_cells hp hz hc
        obtain ⟨b, hb, hb'⟩ := bridge_mem hinc (Or.inr hy) e1 e2 ⟨e3, e4⟩
        exact ⟨b, mem_shearBoxes hbc hb, hb'⟩
      · exact ih c hc
    · rw [if_neg hu] at hc
      by_cases hd : crossDown prev cur = true
      · rw [if_pos hd, List.mem_append, List.mem_cons] at hc
        obtain ⟨-, hz, hy⟩ := hstep.2 hd
        rcases hc with (hc | hc) | hc
        · subst hc; exact hprev
        · have hp : 13 ≤ prev.2.1 := by
            simp only [crossDown, decide_eq_true_eq] at hd
            exact hd.1
          obtain ⟨e1, e2, e3, e4⟩ := bridge_down_cells hp hz hc
          obtain ⟨b, hb, hb'⟩ := bridge_mem hinc (Or.inl hy) e1 e2 ⟨e3, e4⟩
          exact ⟨b, mem_shearBoxes hbc hb, hb'⟩
        · exact ih c hc
      · rw [if_neg hd, List.mem_cons] at hc
        rcases hc with hc | hc
        · subst hc; exact hprev
        · exact ih c hc

/-- **A sheared path is covered by the sheared boxes** of a cover of the path, when its
crossings of the cut are unit `y`-steps. -/
theorem covers_shear {L : List Pt} {S : List (Pt × Pt)} (hch : List.IsChain Step L)
    (hS : Covers L S) : Covers (shear L) (shearBoxes S) := by
  cases L with
  | nil => intro c hc; simp [shear] at hc
  | cons a rest => exact covers_shearGo S rest a hch hS

/-- A unit step is a `Step`. -/
theorem step_of_unit {a b : Pt}
    (h : (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
      (a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ (a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1)) ∨
      (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ (a.2.2 + 1 = b.2.2 ∨ b.2.2 + 1 = a.2.2))) : Step a b := by
  refine ⟨fun hu => ?_, fun hd => ?_⟩
  · simp only [crossUp, decide_eq_true_eq] at hu
    rcases h with ⟨h1, h2⟩ | h | h
    · have := congrArg Prod.fst h1; omega
    · omega
    · omega
  · simp only [crossDown, decide_eq_true_eq] at hd
    rcases h with ⟨h1, h2⟩ | h | h
    · have := congrArg Prod.fst h1; omega
    · omega
    · omega

theorem step_of_cutAdj {a b : Pt} (h : CutAdj a b) : Step a b := by
  refine ⟨fun hu => ?_, fun hd => ?_⟩
  · simp only [crossUp, decide_eq_true_eq] at hu
    rcases h with h | ⟨h1, h2, h3⟩
    · have := h.mpr hu.2
      omega
    · exact ⟨h1, h2, by omega⟩
  · simp only [crossDown, decide_eq_true_eq] at hd
    rcases h with h | ⟨h1, h2, h3⟩
    · have := h.mp hd.1
      omega
    · exact ⟨h1, h2, by omega⟩

theorem isChain_step {L : List Pt} (h : List.IsChain CutAdj L) : List.IsChain Step L :=
  h.imp fun _ _ hab => step_of_cutAdj hab

theorem cutAdj_above {a b : Pt} (ha : 13 ≤ a.2.1) (hb : 13 ≤ b.2.1) : CutAdj a b :=
  Or.inl ⟨fun _ => hb, fun _ => ha⟩

theorem cutAdj_below {a b : Pt} (ha : a.2.1 ≤ 12) (hb : b.2.1 ≤ 12) : CutAdj a b :=
  Or.inl ⟨fun h => by omega, fun h => by omega⟩

/-- A chain from a relation that holds between any two members. -/
theorem isChain_of_forall {α : Type} {R : α → α → Prop} :
    ∀ (L : List α), (∀ a ∈ L, ∀ b ∈ L, R a b) → List.IsChain R L
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    refine List.IsChain.cons_cons (h a (by simp) b (by simp)) (isChain_of_forall (b :: rest) ?_)
    intro x hx y hy
    exact h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

/-- A path above the cut. -/
theorem isChain_above (L : List Pt) (h : ∀ a ∈ L, 13 ≤ a.2.1) : List.IsChain CutAdj L :=
  isChain_of_forall L fun a ha b hb => cutAdj_above (h a ha) (h b hb)

/-- A path below the cut. -/
theorem isChain_below (L : List Pt) (h : ∀ a ∈ L, a.2.1 ≤ 12) : List.IsChain CutAdj L :=
  isChain_of_forall L fun a ha b hb => cutAdj_below (h a ha) (h b hb)

/-- A vertical run upwards. -/
theorem isChain_up (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.range n).map fun k : ℕ => (x, y0 + (k : ℤ), z)) := by
  rw [List.isChain_map]
  cases n with
  | zero => simp
  | succ m =>
    rw [List.isChain_range_succ]
    intro k _
    refine Or.inr ⟨rfl, rfl, Or.inl ?_⟩
    dsimp only
    omega

/-- A vertical run downwards. -/
theorem isChain_down (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.range n).map fun k : ℕ => (x, y0 - (k : ℤ), z)) := by
  rw [List.isChain_map]
  cases n with
  | zero => simp
  | succ m =>
    rw [List.isChain_range_succ]
    intro k _
    refine Or.inr ⟨rfl, rfl, Or.inr ?_⟩
    dsimp only
    omega

/-- A list of naturals cast to integers through the list monad (the elaborated form of
`(List.range n).map fun k => (.., (k : Int), ..)` when the binder is read as an integer), mapped:
the same as mapping the casts. -/
theorem map_bind_cast {β : Type} (f : ℤ → β) :
    ∀ l : List ℕ,
      List.map f (l >>= fun a => pure (a : ℤ)) = l.map (fun a : ℕ => f (a : ℤ))
  | [] => rfl
  | a :: l => by
    have h : ((a :: l) >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) =
        (a : ℤ) :: (l >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) := rfl
    rw [h]
    simp only [List.map_cons, map_bind_cast f l]

/-- A `finRange` list is the `range` list of the values. -/
theorem map_finRange_val {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f :=
  List.ext_getElem (by simp) (fun k h1 h2 => by simp)

/-- A vertical run upwards, indexed by `Fin n`. -/
theorem isChain_upF (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.finRange n).map fun i => (x, y0 + (i.val : ℤ), z)) := by
  rw [map_finRange_val n (fun k : ℕ => (x, y0 + (k : ℤ), z))]
  exact isChain_up x y0 z n

/-- **Chains over a `flatMap`**: each block a chain, every cell of a block related to every
cell of the next block. -/
theorem isChain_flatMap {α β : Type} {R : β → β → Prop} (g : α → List β) :
    ∀ (l : List α), (∀ a ∈ l, g a ≠ [] ∧ List.IsChain R (g a)) →
      List.IsChain (fun a b => ∀ x ∈ g a, ∀ y ∈ g b, R x y) l →
        List.IsChain R (l.flatMap g)
  | [], _, _ => by simp
  | [a], h, _ => by simpa using (h a (by simp)).2
  | a :: b :: rest, h, hc => by
    have hab := (List.isChain_cons_cons.mp hc).1
    have ih := isChain_flatMap g (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (List.isChain_cons_cons.mp hc).2
    rw [List.flatMap_cons]
    refine List.isChain_append.mpr ⟨(h a (by simp)).2, ih, fun x hx y hy => ?_⟩
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (h b (by simp)).1] at hy
    exact hab x (List.mem_of_getLast? hx) y (List.mem_of_mem_head? hy)

/-- The first element of a `flatMap`. -/
theorem head?_flatMap_of {α β : Type} (g : α → List β) (l : List α) (a : α)
    (hl : l.head? = some a) (hg : g a ≠ []) : (l.flatMap g).head? = (g a).head? := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    simp only [List.head?_cons, Option.some.injEq] at hl
    subst hl
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ hg]

/-- The last element of a `flatMap`. -/
theorem getLast?_flatMap_of {α β : Type} (g : α → List β) :
    ∀ (l : List α) (a : α), l.getLast? = some a → g a ≠ [] →
      (l.flatMap g).getLast? = (g a).getLast?
  | [], _, hl, _ => by simp at hl
  | [x], a, hl, hg => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp
  | x :: y :: rest, a, hl, hg => by
    have hl' : (y :: rest).getLast? = some a := hl
    have ih := getLast?_flatMap_of g (y :: rest) a hl' hg
    rw [List.flatMap_cons, List.getLast?_append, ih, List.getLast?_eq_some_getLast hg]
    rfl

/-- The last element of an append whose right part ends in `a`. -/
theorem getLast?_append_some {α : Type} {l₁ l₂ : List α} {a : α}
    (h : l₂.getLast? = some a) :
    (l₁ ++ l₂).getLast? = some a := by
  rw [List.getLast?_append, h]
  rfl

/-- The last element of an append lies in its nonempty right part. -/
theorem mem_of_getLast?_append {α : Type} {l₁ l₂ : List α} {x : α} (h : l₂ ≠ [])
    (hx : x ∈ (l₁ ++ l₂).getLast?) : x ∈ l₂ := by
  rw [getLast?_append_some (List.getLast?_eq_some_getLast h)] at hx
  rw [Option.mem_def, Option.some.injEq] at hx
  rw [← hx]
  exact List.getLast_mem h

theorem head?_finRange {n : ℕ} (h : 0 < n) : (List.finRange n).head? = some ⟨0, h⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ, List.head?_cons]
    exact congrArg some (Fin.ext (by simp))

theorem getLast?_finRange {n : ℕ} (h : 0 < n) :
    (List.finRange n).getLast? = some ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ_last, getLast?_append_some (a := Fin.last k) (by simp)]
    exact congrArg some (Fin.ext (by simp))

theorem nsP_side {Y : ℤ} (hY : 14 ≤ Y) (q : Pt) : (13 ≤ (nsP Y q).2.1 ↔ 13 ≤ q.2.1) := by
  simp only [nsP]
  split_ifs <;> omega

theorem nsP_cutAdj {Y : ℤ} (hY : 14 ≤ Y) {a b : Pt} (h : CutAdj a b) :
    CutAdj (nsP Y a) (nsP Y b) := by
  by_cases hs : (13 ≤ a.2.1 ↔ 13 ≤ b.2.1)
  · refine Or.inl ?_
    rw [nsP_side hY, nsP_side hY]
    exact hs
  · rcases h with h | ⟨h1, h2, h3⟩
    · exact absurd h hs
    · have ha : a.2.1 ≤ 13 := by
        by_contra hc
        exact hs ⟨fun _ => by omega, fun _ => by omega⟩
      have hb : b.2.1 ≤ 13 := by
        by_contra hc
        exact hs ⟨fun _ => by omega, fun _ => by omega⟩
      refine Or.inr ?_
      simp only [nsP, if_neg (show ¬ Y ≤ a.2.1 by omega), if_neg (show ¬ Y ≤ b.2.1 by omega),
        add_zero]
      exact ⟨h1, h2, h3⟩

/-- **North shift with bridge cells keeps a cut-adjacent chain**: every cell moved by `nsP Y`
(`Y ≥ 14`), cells above the cut inserted before or after a cell at `y ≥ 14`. -/
theorem isChain_ins {α : Type} {Y : ℤ} (hY : 14 ≤ Y) (v : α → Pt)
    (pre post : α → List Pt)
    (hins : ∀ a, pre a ++ post a ≠ [] → 14 ≤ (v a).2.1)
    (hup : ∀ a, ∀ d ∈ pre a ++ post a, 13 ≤ d.2.1) (l : List α)
    (h : List.IsChain (fun a b => CutAdj (v a) (v b)) l) :
    List.IsChain CutAdj (l.flatMap fun a => pre a ++ nsP Y (v a) :: post a) := by
  have hblk : ∀ a, ∀ x ∈ pre a ++ nsP Y (v a) :: post a,
      x = nsP Y (v a) ∨ (13 ≤ x.2.1 ∧ 14 ≤ (v a).2.1) := by
    intro a x hx
    rcases List.mem_append.mp hx with hx | hx
    · have hne : pre a ++ post a ≠ [] := by
        intro he
        rw [List.append_eq_nil_iff] at he
        rw [he.1] at hx
        simp at hx
      exact Or.inr ⟨hup a x (List.mem_append_left _ hx), hins a hne⟩
    · rcases List.mem_cons.mp hx with hx | hx
      · exact Or.inl hx
      · have hne : pre a ++ post a ≠ [] := by
          intro he
          rw [List.append_eq_nil_iff] at he
          rw [he.2] at hx
          simp at hx
        exact Or.inr ⟨hup a x (List.mem_append_right _ hx), hins a hne⟩
  have hsh : ∀ q : Pt, 13 ≤ q.2.1 → 13 ≤ (nsP Y q).2.1 := fun q hq => (nsP_side hY q).mpr hq
  apply isChain_flatMap
  · intro a _
    refine ⟨by simp, isChain_of_forall _ fun x hx y hy => ?_⟩
    rcases hblk a x hx with hx' | ⟨hx1, hx2⟩ <;> rcases hblk a y hy with hy' | ⟨hy1, hy2⟩
    · rw [hx', hy']
      exact Or.inl Iff.rfl
    · rw [hx']
      exact cutAdj_above (hsh _ (by omega)) hy1
    · rw [hy']
      exact cutAdj_above hx1 (hsh _ (by omega))
    · exact cutAdj_above hx1 hy1
  · refine h.imp fun a b hab x hx y hy => ?_
    rcases hblk a x hx with hx' | ⟨hx1, hx2⟩ <;> rcases hblk b y hy with hy' | ⟨hy1, hy2⟩
    · rw [hx', hy']
      exact nsP_cutAdj hY hab
    · have hva : 13 ≤ (v a).2.1 := by
        rcases hab with h' | ⟨-, -, h'⟩
        · exact h'.mpr (by omega)
        · omega
      rw [hx']
      exact cutAdj_above (hsh _ hva) hy1
    · have hvb : 13 ≤ (v b).2.1 := by
        rcases hab with h' | ⟨-, -, h'⟩
        · exact h'.mp (by omega)
        · omega
      rw [hy']
      exact cutAdj_above hx1 (hsh _ hvb)
    · exact cutAdj_above hx1 hy1

theorem nsP_mem {Y : ℤ} {bx : Pt × Pt} {q : Pt} (h : InBox bx.1 bx.2 q) :
    InBox (nsB Y bx).1 (nsB Y bx).2 (nsP Y q) := by
  unfold InBox at h ⊢
  simp only [nsB, nsP]
  split_ifs <;> omega

/-- **Covers of a north shift with bridge cells**: the shifted boxes of a cover of the
unshifted cells, and boxes for the inserted cells. -/
theorem covers_ins {α : Type} (Y : ℤ) (v : α → Pt) (pre post : α → List Pt) (l : List α)
    {S D : List (Pt × Pt)} (hS : Covers (l.map v) S)
    (hD : ∀ a ∈ l, ∀ d ∈ pre a ++ post a, ∃ bx ∈ D, InBox bx.1 bx.2 d) :
    Covers (l.flatMap fun a => pre a ++ nsP Y (v a) :: post a) (S.map (nsB Y) ++ D) := by
  intro q hq
  obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
  have hq' : q = nsP Y (v a) ∨ q ∈ pre a ++ post a := by
    rcases List.mem_append.mp hq with h1 | h1
    · exact Or.inr (List.mem_append_left _ h1)
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (List.mem_append_right _ h2)
  rcases hq' with hq' | hq'
  · obtain ⟨bx, hbx, hin⟩ := hS (v a) (List.mem_map_of_mem ha)
    rw [hq']
    exact ⟨nsB Y bx, List.mem_append_left _ (List.mem_map_of_mem hbx), nsP_mem hin⟩
  · obtain ⟨bx, hbx, hin⟩ := hD a ha q hq'
    exact ⟨bx, List.mem_append_right _ hbx, hin⟩

/-- Every cell in its own point box. -/
theorem covers_points (L : List Pt) : Covers L (L.map fun q => (q, q)) :=
  fun q hq => ⟨(q, q), List.mem_map_of_mem hq, inBox_self q⟩

theorem covers_up (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 + (k : ℤ), z)) [upBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, upBox]
  omega

theorem covers_upF (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.finRange n).map fun i => (x, y0 + (i.val : ℤ), z)) [upBox x y0 z n] := by
  rw [map_finRange_val n (fun k : ℕ => (x, y0 + (k : ℤ), z))]
  exact covers_up x y0 z n

theorem covers_down (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 - (k : ℤ), z)) [downBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, downBox]
  omega

end Tile.Geometry.Shear



end

-- source: Tile.Checker.CBPDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.CBPDescriptor

/-- The CBP template namespace premise follows from the same constructors
that establish the store-class alternatives. -/
theorem Template.namespaced {odd : Bool} {i : Nat} (d : Template odd i) :
    ∃ rest, (Template.render i d).2.2 = "c43-r1-BF0:" ++ rest := by
  cases d with
  | nonStore ar km h body =>
      refine ⟨h.suffix ++ body, ?_⟩
      simp only [Template.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | store role => exact ⟨role.body, rfl⟩

/-- Namespace preservation also applies directly to the public arrays. -/
theorem template_array_namespaced {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest := by
  exact LocatedTree.array_lookup_property Template.render
    (fun _ value => ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest)
    (fun _ d => d.namespaced) t h

/-- Every private spelling is generated by one of the original allowed
namespace forms. This theorem does not traverse a generated private array. -/
theorem Private.namespaced (d : Private) :
    (∃ rest, d.render = "c43-r1-BF0:" ++ rest) ∨
    (∃ rest, d.render = "c43-r1-FUP0:" ++ rest) ∨
    d.render = lftText false ∨ d.render = lftText true := by
  cases d with
  | nonStore h body =>
      refine Or.inl ⟨h.suffix ++ body, ?_⟩
      simp only [Private.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | fup body => exact Or.inr (Or.inl ⟨body, rfl⟩)
  | lft odd => cases odd <;> simp [Private.render]

/-- A public private-array lookup has an actual descriptor preimage. The
consumer may eliminate its three constructors to recover both namespace and
non-store-head alternatives, without ASCII assumptions on its payload. -/
theorem private_array_descriptor {n : Nat}
    (t : LocatedTree (fun _ => Private) 0 n) {i : Nat} {value : String}
    (h : (t.render (fun _ d => d.render)).toList.toArray[i]? = some value) :
    ∃ d : Private, value = d.render := by
  exact LocatedTree.array_lookup_property (fun _ d => d.render)
    (fun _ value => ∃ d : Private, value = d.render)
    (fun _ d => ⟨d, rfl⟩) t h

end Tile.Checker.CBPDescriptor



end

-- source: Tile.Blocks.StatewiseClean
section

set_option autoImplicit false

namespace Tile.Blocks

namespace DynamicalObligations

open Tile.ATAM

section Clean

open Tile.Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {Label TargetLabel : Type*} [DecidableEq Label]

/-- Being near a represented block survives growth of the decoded target. -/
theorem nearRepresented_mono
    (slice : SliceEmbedding targetDim simulatorDim)
    {small large : Configuration (Geometry.Position targetDim)
      (TileType targetDim (GluePort TargetLabel))}
    (hsub : Configuration.IsSubconfiguration small large)
    {p : Geometry.Position simulatorDim}
    (h : NearRepresented slice small p) : NearRepresented slice large p := by
  obtain ⟨q, hq, hnear⟩ := h
  exact ⟨q, hsub.support_mono hq, hnear⟩

/-- Hence the per-cell clean condition is a monotone occurrence property, the
hypothesis `statewise_of_producible` asks for. -/
theorem blockNearRepresented_mono
    (R : Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort Label)) (TileType targetDim (GluePort TargetLabel)))
    (slice : SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim Label) :
    System.StatewiseMonotone S (BlockNearRepresented R slice S) := by
  intro small large hsub q tile h p hp
  exact nearRepresented_mono slice (R.represented_mono slice hsub) (h p hp)

/-- The per-cell invariant delivers `MapsCleanly`. -/
theorem mapsCleanly_of_statewise
    (R : Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort Label)) (TileType targetDim (GluePort TargetLabel)))
    (slice : SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim Label) {assembly : S.State}
    (h : System.StatewiseHolds S (BlockNearRepresented R slice S) assembly) :
    R.MapsCleanly slice assembly.1 := by
  refine Or.inr ?_
  intro p hp
  rcases (occupiedBlock_iff_exists_physical assembly.1 p).mp hp with ⟨cell, hcell, hsup⟩
  rw [Configuration.mem_support] at hsup
  rcases Option.ne_none_iff_exists'.mp hsup with ⟨tile, htile⟩
  exact h cell tile htile p hcell

end Clean

end DynamicalObligations

end Tile.Blocks



end

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

/-- Axis interpolation keeps the first coordinate between its endpoints. -/
theorem axisSegment_x_between (a b q : Pt) (hq : q ∈ axisSegment a b) :
    min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 := by
  by_cases hx0 : b.1 - a.1 = 0
  · have hab : a.1 = b.1 := by omega
    by_cases hy0 : b.2.1 - a.2.1 = 0
    · have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
          (a.1, a.2.1,
            a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * ((i + 1 : Nat) : Int))) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1,
            a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
  · by_cases hp : 0 < b.1 - a.1
    · have hablt : a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
          (a.1 + ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn : i < (b.1 - a.1).natAbs := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
      omega
    · have hneg : b.1 - a.1 < 0 := by omega
      have hablt : ¬a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun (i : Nat) =>
          (a.1 + (-1 + -(i : Int)), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [show b.1 - a.1 = -(a.1 - b.1) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)] at hn'
      omega

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

/-- The station row fits inside half a block: `32L + 20 < H`. -/
theorem width_lt_half (n : ℕ) : 32 * Lz n + 20 < 17 * hz n + 170 := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold Lz hz
  omega

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Passes.Fan.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Driver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Driver

/-- The eight fixed reader roles satisfy the station boundary clauses. -/
theorem reader_geometry (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ readerPiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨role, hrole, heq⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrole
  rcases hrole with h | h | h | h | h | h | h | h <;> subst role <;>
    cases b <;> subst q <;> simp [readerPos, pos]

theorem guide_point_geometry :
    ∀ i : Fin 63,
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i;
      -1 ≤ a.1 ∧ a.1 ≤ 31 ∧
      (a.1 = -1 → a.2.2 ≤ 2 ∧ pos a.1 a.2.1 a.2.2 ≠ pos (-1) 1 0) ∧
      (a.1 = 31 → pos a.1 a.2.1 a.2.2 = pos 31 1 0 ∨ 6 ≤ a.2.2) := by
  decide

theorem guide_geometry (p : Parity) (next : Tile.Construction.Passes.Fan.Core.State)
    (q : PhysicalMove 3 Label) (hq : q ∈ guidePiece p next) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact guide_point_geometry i

theorem excursionPoint_x_bounds :
    ∀ (w : Output) (i : Fin (excursionPoints w).length),
      2 ≤ (excursionPoint w i).1 ∧ (excursionPoint w i).1 ≤ 4 := by
  decide

theorem excursion_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ excursionPiece p s b) :
    2 ≤ q.1 0 ∧ q.1 0 ≤ 4 := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact excursionPoint_x_bounds (output s b) i

theorem rawStore_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ rawStorePiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | false =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos]
      | true =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;> simp [pos]
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos]
  · cases p with
    | false =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos]
    | true =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos]

theorem rawStore_low_face (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State)
    (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ rawStorePiece p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | false =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos] at hlo
      | true =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;>
            cases b <;> simp [sourceStartY, pos] at hlo ⊢
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos] at hlo ⊢
  · cases p with
    | false =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos] at hlo
    | true =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos] at hlo ⊢

theorem northShift_low_face (y : Int) (hy : 2 ≤ y)
    (r : Position 3) (hx : r 0 = -1) (hz : r 2 ≤ 2)
    (hne : r ≠ pos (-1) 1 0) :
    (northShift y r) 2 ≤ 2 ∧ northShift y r ≠ pos (-1) 1 0 := by
  constructor
  · simpa [northShift, pos] using hz
  · intro heq
    have hy' := congrArg (fun q : Position 3 => q 1) heq
    have hz' := congrArg (fun q : Position 3 => q 2) heq
    simp [northShift, pos] at hy' hz'
    by_cases hc : y ≤ r 1
    · simp [hc] at hy'
      omega
    · simp [hc] at hy'
      apply hne
      funext axis
      fin_cases axis <;> simp [pos, hx, hy', hz']

theorem nativeStore_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStorePiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hx := rawStore_x_bounds p s b a ha
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · rw [hc] at hx
    simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, storeX, pos]
    · subst q
      simpa [northShift, pos] using hx
  · simp only [hc, ↓reduceIte, List.mem_singleton] at hqa
    subst q
    simpa [northShift, pos] using hx

theorem nativeStore_low_face (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStorePiece p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hy : 2 ≤ sourceStoreY (output s b).1 := by
    cases (output s b).1 <;> simp [sourceStoreY]
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp [hc] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, sourceStoreY, pos] at hlo ⊢
    · subst q
      have hrawx : a.1 0 = -1 := by
        rw [hc]
        simpa [northShift, pos] using hlo
      obtain ⟨hz, hne⟩ := rawStore_low_face p s b a ha hrawx
      simpa [hc] using northShift_low_face _ hy a.1 hrawx hz hne
  · simp [hc] at hqa
    subst q
    have hrawx : a.1 0 = -1 := by simpa [northShift, pos] using hlo
    obtain ⟨hz, hne⟩ := rawStore_low_face p s b a ha hrawx
    exact northShift_low_face _ hy a.1 hrawx hz hne

theorem returnPoint_x_bounds :
    ∀ (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length),
      3 ≤ (returnPoint p w i).1 ∧ (returnPoint p w i).1 ≤ 6 := by
  decide

theorem nativeReturnPath_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State)
    (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeReturnPath p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 6 := by
  unfold nativeReturnPath at hq
  obtain ⟨i, _, hqi⟩ := List.mem_flatMap.mp hq
  have hx := returnPoint_x_bounds p (output s b).1 i
  by_cases hc : crossesDown p (output s b).1 i
  · simp [hc] at hqi
    rcases hqi with h | h
    · subst q
      simpa [northShift, pos] using hx
    · subst q
      cases p <;> simp [returnBridge, pos]
  · simp [hc] at hqi
    subst q
    simpa [northShift, pos] using hx

theorem nativeReturn_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeReturnPiece p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 7 := by
  unfold nativeReturnPiece at hq
  rcases List.mem_append.mp hq with hpath | htail
  · have hx := nativeReturnPath_x_bounds p s b q hpath
    omega
  · obtain ⟨a, ha, heq⟩ := List.mem_map.mp htail
    subst q
    cases p <;> simp [evenLoTail, oddLoTail, pos] at ha ⊢
    · rcases ha with h | h | h <;> subst a <;> simp [pos]
    · subst a
      simp [pos]

theorem nativeStation_geometry (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStationPiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  unfold nativeStationPiece at hq
  rcases List.mem_append.mp hq with hpre | hreturn
  · rcases List.mem_append.mp hpre with hpre' | hexcursion
    · rcases List.mem_append.mp hpre' with hreader | hstore
      · exact reader_geometry p s b q hreader
      · have hx := nativeStore_x_bounds p s b q hstore
        refine ⟨hx.1, by omega, ?_, ?_⟩
        · intro hlow
          exact nativeStore_low_face p s b q hstore hlow
        · intro hhigh
          omega
    · have hx := excursion_x_bounds p s b q hexcursion
      refine ⟨by omega, by omega, by omega, by omega⟩
  · have hx := nativeReturn_x_bounds p s b q hreturn
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem template_geometry (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ (fanDriver p).template s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  change q ∈ stationPiece p s b at hq
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hnative | hguide
    · exact nativeStation_geometry p s b q hnative
    · exact guide_geometry p (nextState s b) q hguide
  · simp at hfork
    subst q
    simp [pos]

end Tile.Construction.Passes.Fan.Driver

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWord

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Select.Select (encF)

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralWord



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- Both original quantified obligations follow from the shared descriptor
constructors and actual public-array lookups. -/
theorem cbpCodebookNamespaced : CBPCodebookNamespaced := by
  constructor
  · intro odd i value h
    cases odd
    · exact template_array_namespaced evenTemplatesDescTree h
    · exact template_array_namespaced oddTemplatesDescTree h
  · intro odd i value h
    have hd : ∃ descriptor : Private, value = descriptor.render := by
      cases odd
      · exact private_array_descriptor evenPrivateDescTree h
      · exact private_array_descriptor oddPrivateDescTree h
    obtain ⟨descriptor, rfl⟩ := hd
    exact descriptor.namespaced

end Tile.Construction.Passes.Cbp.DescriptorFacts



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

/-- Axis interpolation also stays between the endpoint y coordinates.
When x changes, y is constant; otherwise exchange x and y and reuse the
source interpolation theorem. -/
theorem axisSegment_y_between (a b q : Pt)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
    min a.2.1 b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ max a.2.1 b.2.1 := by
  by_cases hx : b.1-a.1 = 0
  · have hswap : (Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b).map swapXY =
        Tile.Construction.Passes.Fan.StructuralGuide.axisSegment (swapXY a) (swapXY b) := by
      simp [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,swapXY,hx,List.map_map,
          Function.comp_def]
      split_ifs <;> simp [List.map_map,Function.comp_def,swapXY]
    have hm := List.mem_map_of_mem (f := swapXY) hq
    rw [hswap] at hm
    exact Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between _ _ _ hm
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),
          a.2.1,a.2.2)) := by
      simpa [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨min_le_left _ _,le_max_left _ _⟩

/-- A source polyline stays in every rectangle containing its corners.
The proof is independent of path length and of DELAY control labels. -/
theorem polyline_xy_bounds (xs : List Pt) (xlo xhi ylo yhi : Int) :
    (∀ q ∈ xs, xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi) →
    ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs,
      xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi := by
  induction xs with
  | nil => simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  | cons a xs ih =>
    intro h q hq
    cases xs with
    | nil =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_singleton] at hq
      subst q
      exact h a (by simp)
    | cons b rest =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_cons,
          List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · have ha := h a (by simp)
        have hb := h b (by simp)
        have hx := Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between a b q hs
        have hy := axisSegment_y_between a b q hs
        have hxl := le_min ha.1 hb.1
        have hxu := max_le ha.2.1 hb.2.1
        have hyl := le_min ha.2.2.1 hb.2.2.1
        have hyu := max_le ha.2.2.2 hb.2.2.2
        omega
      · exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF1o.slots_eq : BF1o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF1o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2o.slots_eq : BF2o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF2o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3o.slots_eq : BF3o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF3o.data_eq).trans (Data.withTable_slots _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Passes.Delay.PrefixAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry

/-- Successive values of an indexed unit walk form a chain, including its
zeroth point. This is independent of how long the interpolation runs. -/
theorem indexed_chain (f : Nat → Pt) (n : Nat)
    (hstep : ∀ i, i < n → Adjacent (f i) (f (i+1))) :
    List.IsChain Adjacent (f 0 :: (List.range n).map (fun i => f (i+1))) := by
  have h : List.IsChain Adjacent ((List.range (n+1)).map f) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact hstep i (by omega)
  simpa only [List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Nat.succ_eq_add_one] using h

theorem x_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1+e*((i+1 : Nat):Int),a.2.1,a.2.2))) := by
  have h := indexed_chain (fun i => (a.1+e*(i:Int),a.2.1,a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem y_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1+e*((i+1 : Nat):Int),a.2.2))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1+e*(i:Int),a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem z_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1,a.2.2+e*((i+1 : Nat):Int)))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1,a.2.2+e*(i:Int))) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

/-- Every source axis interpolation is a unit walk from its source. -/
theorem axisSegment_chain (a b : Pt) : List.IsChain Adjacent (a :: axisSegment a b) := by
  simp only [axisSegment]
  split
  · exact x_chain a _ (by split_ifs <;> simp) _
  · split
    · exact y_chain a _ (by split_ifs <;> simp) _
    · exact z_chain a _ (by split_ifs <;> simp) _

/-- A finite indexed line ends at its final index. -/
theorem indexed_last (f : Nat → Pt) (n : Nat) :
    (f 0 :: (List.range n).map (fun i => f (i+1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i+1)) =
      (List.range (n+1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

/-- Signed interpolation traverses the entire endpoint difference. -/
theorem step_endpoint (a b : Int) :
    a + (if 0 < b-a then 1 else -1) * ((b-a).natAbs : Int) = b := by
  by_cases hp : 0 < b-a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg,
      Int.natAbs_of_nonneg (by omega)]
    omega

/-- Unlike arbitrary corner pairs, aligned corners interpolate to their
stated destination; this is the seam condition for polyline composition. -/
theorem axisSegment_last (a b : Pt) (ha : Aligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold Aligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
    have h := indexed_last
      (fun i => (a.1+(if 0 < b.1-a.1 then 1 else -1)*(i:Int),a.2.1,a.2.2))
      (b.1-a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
      have h := indexed_last
        (fun i => (a.1,a.2.1+(if 0 < b.2.1-a.2.1 then 1 else -1)*(i:Int),a.2.2))
        (b.2.1-a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := indexed_last
        (fun i => (a.1,a.2.1,a.2.2+(if 0 < b.2.2-a.2.2 then 1 else -1)*(i:Int)))
        (b.2.2-a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

theorem polyline_cons_head (a : Pt) (xs : List Pt) :
    polyline (a :: xs) = a :: (polyline (a :: xs)).tail := by
  cases xs <;> simp [polyline, List.cons_append]

/-- Alignment at source corners makes the concatenation of their axis
interpolations a unit walk. Shared segment endpoints are included only once. -/
theorem polyline_chain (xs : List Pt) (h : List.IsChain Aligned xs) :
    List.IsChain Adjacent (polyline xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => exact .singleton a
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp (axisSegment_last a b hab)
      change List.IsChain Adjacent ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1)
      rw [hp, List.append_assoc, List.singleton_append, List.drop_one]
      apply List.isChain_split.mpr
      constructor
      · rw [← hp]
        exact axisSegment_chain a b
      · rw [← polyline_cons_head]
        exact ih hr

theorem head_tail_last (b : Pt) (xs : List Pt) (h : xs.head? = some b) :
    ((xs.drop 1).getLast?).or (some b) = xs.getLast? := by
  cases xs with
  | nil => simp at h
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst a
    cases rest <;> rfl

/-- Aligned interpolation preserves the last source corner. -/
theorem polyline_last (xs : List Pt) (h : List.IsChain Aligned xs) :
    (polyline xs).getLast? = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      change ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1).getLast? = _
      rw [List.getLast?_append, axisSegment_last a b hab,
        head_tail_last b (polyline (b :: rest)) (by cases rest <;> rfl)]
      simpa only [List.getLast?_cons_cons] using ih hr

end Tile.Construction.Passes.Delay.PrefixAdjacency



end

-- source: Tile.Construction.Passes.Lift.PolylineShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PolylineShear

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment Pt)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned polyline_chain polyline_last)

theorem isChain_of_alignedB : ∀ xs : List Pt, alignedB xs = true → List.IsChain Aligned xs
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    simp only [alignedB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.IsChain.cons_cons h.1 (isChain_of_alignedB (b :: rest) h.2)

/-- **The source polyline is the polyline of `Tile.Geometry.Segments`.** -/
theorem polyline_eq_seg : ∀ xs : List Pt, polyline xs = Tile.Geometry.Segments.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    show a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 =
      Tile.Geometry.Segments.polyline (a :: b :: rest)
    rw [polyline_eq_seg (b :: rest)]
    rfl

/-- A source polyline lies in the segment boxes of its corners. -/
theorem covers_polyline (xs : List Pt) :
    Tile.Geometry.Segments.Covers (polyline xs) (Tile.Geometry.Segments.pieceBoxes xs) := by
  rw [polyline_eq_seg]
  exact Tile.Geometry.Segments.covers_polyline xs

/-- Through aligned corners, the crossings of the shear cut are unit `y`-steps. -/
theorem step_chain {xs : List Pt} (h : List.IsChain Aligned xs) :
    List.IsChain Tile.Geometry.Shear.Step (polyline xs) :=
  (polyline_chain xs h).imp fun _ _ hab => Tile.Geometry.Shear.step_of_unit hab

/-- The same with one more cell `d` after the last corner `c`. -/
theorem step_chain_append {xs : List Pt} {c d : Pt} (h : List.IsChain Aligned xs)
    (hl : xs.getLast? = some c) (hd : Tile.Geometry.Shear.Step c d) :
    List.IsChain Tile.Geometry.Shear.Step (polyline xs ++ [d]) := by
  rw [List.isChain_append]
  refine ⟨step_chain h, .singleton d, ?_⟩
  intro x hx y hy
  rw [polyline_last xs h, hl] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
  subst hx
  subst hy
  exact hd

end Tile.Construction.Passes.Lift.PolylineShear



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt)

open Tile.Geometry.Segments (pieceBoxes Covers covers_single InBox)

open Tile.Geometry.Shear (shear shearBoxes covers_shear)

open Tile.Construction.Passes.Lift.PolylineShear (covers_polyline step_chain step_chain_append isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

/-- **Annotating keeps the cells.** -/
theorem annotateR_cells : ∀ (pr : Pt) (L : List MoveR), (annotateR pr L).map EntR.c = L.map cellR
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotateR, List.map_cons, cellR, annotateR_cells (P3 m.1) rest]

theorem bridgeMovesR_cells (a b : MoveR) (g : LR) (up : Bool) :
    (bridgeMovesR a b g up).map cellR = Tile.Geometry.Shear.bridge (cellR a) (cellR b) up := by
  simp only [bridgeMovesR, Tile.Geometry.Shear.bridge, List.map_map]
  rfl

/-- **The shear commutes with the cells.** -/
theorem shearGoR_cells : ∀ (L : List MoveR) (prev sprev : MoveR),
    (shearGoR prev sprev L).map cellR =
      Tile.Geometry.Shear.shearGo (cellR prev) (cellR sprev) (L.map cellR)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpR prev cur = Tile.Geometry.Shear.crossUp (cellR prev) (cellR cur) := rfl
    have hd : crossesDownR prev cur = Tile.Geometry.Shear.crossDown (cellR prev) (cellR cur) :=
      rfl
    have hs : cellR (shiftedR cur) = Tile.Geometry.Shear.shP (cellR cur) := rfl
    have hbb : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (beforeBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (afterBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have ih := shearGoR_cells rest
    simp only [shearGoR, Tile.Geometry.Shear.shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesR_cells, hbb, hab, hs, ih]

theorem shearMovesR_cells (L : List MoveR) :
    (shearMovesR L).map cellR = shear (L.map cellR) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesR, shear, List.map_cons]
    exact shearGoR_cells rest a (shiftedR a)

/-- The cells of a serial piece are its points. -/
theorem serialPieceR_cells (xs : List Pt) (producer : Pt) (incoming : LR) (edge : ℕ → LR)
    (finalPort : Option (Direction 3 × LR)) :
    (serialPieceR xs producer incoming edge finalPort).map cellR = xs := by
  have h : (serialPieceR xs producer incoming edge finalPort).map cellR =
      (List.finRange xs.length).map xs.get := by
    simp only [serialPieceR, List.map_map]
    rfl
  rw [h]
  first
    | exact List.finRange_map_get xs
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp)

theorem eT_cells :
    eT.map EntR.c =
      shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline tailCR ++ [(31, 8, 5)]) := by
  rw [eT, annotateR_cells, TR, shearMovesR_cells, List.map_append, tailPieceR, serialPieceR_cells]
  all_goals rfl

theorem eLo_cells (first : Bool) :
    (eLo first).map EntR.c = shear (lowerPoints 31 0 first) := by
  rw [eLo, annotateR_cells, LoR, shearMovesR_cells, lowerPieceR, serialPieceR_cells]

theorem eH_cells : eH.map EntR.c = shear (headPoints (-1) 0) := by
  rw [eH, annotateR_cells, HR, shearMovesR_cells, headPieceR, serialPieceR_cells]

theorem coverT : Covers (eT.map EntR.c) boxT := by
  rw [eT_cells]
  exact covers_shear
    (step_chain_append (c := (32, 8, 5)) (isChain_of_alignedB _ (by decide)) rfl (by decide))
    ((covers_polyline tailCR).append (covers_single _))

theorem coverLo (first : Bool) : Covers ((eLo first).map EntR.c) (boxLo first) := by
  rw [eLo_cells]
  exact covers_shear (step_chain (isChain_of_alignedB _ (by cases first <;> decide)))
    (covers_polyline _)

theorem coverH : Covers (eH.map EntR.c) boxH := by
  rw [eH_cells]
  exact covers_shear (step_chain (isChain_of_alignedB _ (by decide))) (covers_polyline _)

theorem coverW : Covers (eW.map EntR.c) boxW := by
  rw [eW, annotateR_cells, WR, List.map_append, westPieceR, List.map_map]
  refine Covers.append ?_ (covers_single _)
  intro q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hi := i.isLt
  refine ⟨((29, 8, 5), (0, 8, 5)), by simp, ?_⟩
  show InBox (29, 8, 5) (0, 8, 5) (31 - 2 - ((i.val : ℕ) : ℤ), 8, 5)
  simp only [InBox]
  omega

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Lift.Lift1StationShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1StationShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Geometry.Segments (Covers InBox pieceBoxes covers_single inBox_self)

open Tile.Geometry.Shear

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt MoveL LL P3 Ent annotate ents stationL stationPieceL nativeStationPieceL readerPieceL nativeStorePieceL rawStorePieceL nativeReturnPieceL nativeReturnPathL loPieceL guidePieceL forkTileL storeBridgeL returnBridgeL shearMovesL shearGoL shiftedL crossesUpL crossesDownL crossedGlueL beforeBridgeL afterBridgeL bridgeMovesL)

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown)

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint)

theorem annotate_cells : ∀ (pr : Pt) (l : List MoveL), (annotate pr l).map Ent.c = l.map cellL
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotate, List.map_cons, cellL, annotate_cells (P3 m.1) rest]

theorem bridgeMovesL_cells (a b : MoveL) (g : LL) (up : Bool) :
    (bridgeMovesL a b g up).map cellL = bridge (cellL a) (cellL b) up := by
  simp only [bridgeMovesL, bridge, List.map_map]
  rfl

theorem shearGoL_cells : ∀ (L : List MoveL) (prev sprev : MoveL),
    (shearGoL prev sprev L).map cellL = shearGo (cellL prev) (cellL sprev) (L.map cellL)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpL prev cur = crossUp (cellL prev) (cellL cur) := rfl
    have hd : crossesDownL prev cur = crossDown (cellL prev) (cellL cur) := rfl
    have hs : cellL (shiftedL cur) = shP (cellL cur) := rfl
    have hbb : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (beforeBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (afterBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have ih := shearGoL_cells rest
    simp only [shearGoL, shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesL_cells, hbb, hab, hs, ih]

theorem shearMovesL_cells (L : List MoveL) : (shearMovesL L).map cellL = shear (L.map cellL) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesL, shear, List.map_cons]
    exact shearGoL_cells rest a (shiftedL a)

/-- **The station cells are the shear of the unsheared station cells.** -/
theorem ents_shear (p : Parity) (b w : Bool) :
    (ents p b w).map Ent.c = shear ((stationPieceL p b w).map cellL) := by
  rw [Tile.Construction.Passes.Lift.Lift1J.ents, annotate_cells,
      Tile.Construction.Passes.Lift.Lift1J.stationL, shearMovesL_cells]

theorem reader_cells (b : Bool) : (readerPieceL b).map cellL = readerC b := by
  cases b <;> rfl

theorem rawStore_cells (p : Parity) (b w : Bool) :
    (rawStorePieceL p b w).map cellL = startC p b ++ runC p b w ++ termC p w := by
  cases p <;> simp only [rawStorePieceL, startC, runC, termC, List.map_append, List.map_map] <;> rfl

theorem map_flatMap' {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_append, map_flatMap' f g l]

theorem store_cells (p : Parity) (b w : Bool) :
    (nativeStorePieceL p b w).map cellL = storeC p b w := by
  rw [nativeStorePieceL, map_flatMap', storeC]
  congr 1
  funext m
  dsimp only
  unfold preS
  split_ifs <;> rfl

theorem return_cells (p : Parity) (w : Bool) : (nativeReturnPathL p w).map cellL = retC p w := by
  rw [nativeReturnPathL, map_flatMap', retC]
  congr 1
  funext i
  dsimp only
  unfold postR
  cases crossesDown p w i <;> rfl

theorem lo_cells (p : Parity) : (loPieceL p).map cellL = loC p := by
  cases p <;> rfl

theorem guide_cells : guidePieceL.map cellL = guideC := by
  simp only [guidePieceL, guideC, List.map_map]
  rfl

/-- **The unsheared station cells, piece by piece.** -/
theorem cells_eq (p : Parity) (b w : Bool) :
    (stationPieceL p b w).map cellL =
      readerC b ++ storeC p b w ++ (retC p w ++ loC p) ++ guideC ++ [(31, 1, 0)] := by
  rw [stationPieceL, nativeStationPieceL, Tile.Construction.Passes.Lift.Lift1J.nativeReturnPieceL]
  simp only [List.map_append, reader_cells, store_cells, return_cells, lo_cells, guide_cells,
    List.map_cons, List.map_nil]
  rfl

theorem storeY_ge (w : Bool) : 16 ≤ sourceStoreY w := by cases w <;> decide

theorem reader_below (b : Bool) : ∀ q ∈ readerC b, q.2.1 ≤ 12 := by
  cases b <;> decide

theorem start_below (p : Parity) (b : Bool) : ∀ q ∈ startC p b, q.2.1 ≤ 12 := by
  cases p <;> cases b <;> decide

theorem term_above (p : Parity) (w : Bool) : ∀ q ∈ termC p w, 13 ≤ q.2.1 := by
  cases p <;> cases w <;> decide

theorem lo_below (p : Parity) : ∀ q ∈ loC p, q.2.1 ≤ 12 := by
  cases p <;> decide

theorem guidePoints_eq :
    Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
      Tile.Construction.Passes.Fan.StructuralGuide.polyline guideCorners := rfl

theorem mem_guidePoints (i : Fin 63) :
    thisPoint i ∈ Tile.Construction.Passes.Fan.StructuralGuide.guidePoints := by
  unfold thisPoint Tile.Construction.Passes.Fan.StructuralGuide.sourcePoint
  exact List.getElem_mem ..

theorem cover_guide : Covers guideC (pieceBoxes guideCorners) := by
  intro q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have h := mem_guidePoints i
  rw [guidePoints_eq] at h
  exact Tile.Construction.Passes.Lift.PolylineShear.covers_polyline guideCorners _ h

theorem guide_below : ∀ q ∈ guideC, q.2.1 ≤ 12 := by
  intro q hq
  have h := Tile.Geometry.Segments.region_of_covers cover_guide
    (x0 := 7) (x1 := 31) (y0 := 1) (y1 := 9) (z0 := 0) (z1 := 7) (by decide) q hq
  unfold Tile.Geometry.Segments.InReg at h
  omega

theorem guideC_ne : guideC ≠ [] := by
  simp [guideC]

/-- The first source store move. -/
theorem rawStore_head (p : Parity) (b w : Bool) :
    ∃ t, (rawStorePieceL p b w).head? = some (pos 0 (sourceStartY b) 0, t) :=
  ⟨Tile.Construction.Passes.Lift.Lift1J.startTileL p b, rfl⟩

/-- The last source store move. -/
theorem rawStore_last (p : Parity) (b w : Bool) :
    ∃ t, (rawStorePieceL p b w).getLast? = some (pos 2 (sourceStoreY w) 0, t) := by
  cases p <;>
    exact ⟨_, by
      rw [rawStorePieceL]
      simp only [List.getLast?_append]
      rfl⟩

theorem pos_ne_z {a b c a' b' c' : ℤ} (h : c ≠ c') : pos a b c ≠ pos a' b' c' := by
  intro he
  have h2 := congrFun he 2
  exact h h2

theorem store_head_below (p : Parity) (b w : Bool) :
    ∀ y ∈ (storeC p b w).head?, y.2.1 ≤ 12 := by
  obtain ⟨t, ht⟩ := rawStore_head p b w
  intro y hy
  rw [storeC, head?_flatMap_of
    (fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []) _ _ ht (by simp)] at hy
  have hpre : preS p w (pos 0 (sourceStartY b) 0, t) = [] := by
    unfold preS
    exact if_neg (pos_ne_z (by decide))
  rw [hpre] at hy
  simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]
  change sourceStartY b + (if sourceStoreY w ≤ sourceStartY b then 1 else 0) ≤ 12
  cases b <;> cases w <;> decide

theorem store_last_above (p : Parity) (b w : Bool) :
    ∀ x ∈ (storeC p b w).getLast?, 13 ≤ x.2.1 := by
  obtain ⟨t, ht⟩ := rawStore_last p b w
  intro x hx
  rw [storeC, getLast?_flatMap_of
    (fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []) _ _ ht (by simp)] at hx
  have hpre : preS p w (pos 2 (sourceStoreY w) 0, t) = [] := by
    unfold preS
    exact if_neg (pos_ne_z (by decide))
  rw [hpre] at hx
  simp only [List.nil_append, List.getLast?_singleton, Option.mem_def,
    Option.some.injEq] at hx
  rw [← hx]
  change 13 ≤ sourceStoreY w + (if sourceStoreY w ≤ sourceStoreY w then 1 else 0)
  cases w <;> decide

theorem returnPoints_pos (p : Parity) (w : Bool) : 0 < (returnPoints p w).length := by
  cases p <;> cases w <;> decide

theorem ret_head_above (p : Parity) (w : Bool) :
    ∀ y ∈ (retC p w).head?, 13 ≤ y.2.1 := by
  intro y hy
  rw [retC, head?_flatMap_of
    (fun i => ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i) _ _
    (head?_finRange (returnPoints_pos p w)) (by simp)] at hy
  simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]
  have h0 : (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 = sourceStoreY w := by
    cases p <;> cases w <;> rfl
  change 13 ≤ (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 +
    (if sourceStoreY w ≤ (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 then 1 else 0)
  rw [h0]
  have := storeY_ge w
  split_ifs <;> omega

theorem ret_last_below (p : Parity) (w : Bool) :
    ∀ x ∈ (retC p w).getLast?, x.2.1 ≤ 12 := by
  intro x hx
  rw [retC, getLast?_flatMap_of
    (fun i => ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i) _ _
    (getLast?_finRange (returnPoints_pos p w)) (by simp)] at hx
  have hc : crossesDown p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩ = false := by
    cases p <;> cases w <;> rfl
  have h1 : (returnPoint p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩).2.1 = 1 := by
    cases p <;> cases w <;> rfl
  have hpost : postR p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩ = [] := by
    unfold postR
    rw [hc]
    rfl
  rw [hpost] at hx
  simp only [List.nil_append, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
  rw [← hx]
  simp only [nsP]
  rw [h1]
  have := storeY_ge w
  split_ifs <;> omega

theorem chain_rawStore (p : Parity) (b w : Bool) :
    List.IsChain CutAdj (startC p b ++ runC p b w ++ termC p w) := by
  have hn : 0 < northRunCount b w := by cases b <;> cases w <;> decide
  have hrunH : (runC p b w).head? = some (storeX p, sourceStartY b + 1 + 0, 2) := by
    rw [runC, List.head?_map, head?_finRange hn]
    rfl
  have hrunL : (runC p b w).getLast? =
      some (storeX p, sourceStartY b + 1 + ((northRunCount b w - 1 : ℕ) : ℤ), 2) := by
    rw [runC, List.getLast?_map, getLast?_finRange hn]
    rfl
  have hstartL : (startC p b).getLast? = some (storeX p, sourceStartY b, 2) := by
    rw [startC]
    exact getLast?_append_some rfl
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨isChain_below _ (start_below p b),
    isChain_upF (storeX p) (sourceStartY b + 1) 2 (northRunCount b w), fun x hx y hy => ?_⟩,
    isChain_above _ (term_above p w),
    fun x hx y hy => ?_⟩
  · rw [hstartL, Option.mem_def, Option.some.injEq] at hx
    rw [hrunH, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact Or.inr ⟨rfl, rfl, Or.inl (by dsimp only; omega)⟩
  · rw [getLast?_append_some hrunL, Option.mem_def, Option.some.injEq] at hx
    refine cutAdj_above ?_ (term_above p w y (List.mem_of_mem_head? hy))
    rw [← hx]
    change 13 ≤ sourceStartY b + 1 + ((northRunCount b w - 1 : ℕ) : ℤ)
    cases b <;> cases w <;> decide

/-- The even return points, by pieces. -/
theorem even_pieces (w : Bool) :
    Tile.Construction.Passes.Delay.Return.evenReturnPoints w =
      ((if w then [(3, sourceStoreY w, 0), (3, 17, 0), (3, 18, 0)] else [(3, sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      (List.range 17).map (fun k : ℕ => ((3 : ℤ), (17 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)] := by
  unfold Tile.Construction.Passes.Delay.Return.evenReturnPoints
  rfl

/-- The odd return points, by pieces. -/
theorem odd_pieces (w : Bool) :
    Tile.Construction.Passes.Delay.Return.oddReturnPoints w =
      ([(3, sourceStoreY w, 0), (4, sourceStoreY w, 0), (4, sourceStoreY w, 1),
        (4, sourceStoreY w, 2), (4, sourceStoreY w, 3)] ++
        (List.range (19 - sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), sourceStoreY w + 1 + (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      (List.range 18).map (fun k : ℕ => ((5 : ℤ), (18 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)] := by
  unfold Tile.Construction.Passes.Delay.Return.oddReturnPoints
  simp only [map_bind_cast]

theorem returnPoints_even (w : Bool) :
    returnPoints .even w = Tile.Construction.Passes.Delay.Return.evenReturnPoints w := rfl

theorem returnPoints_odd (w : Bool) :
    returnPoints .odd w = Tile.Construction.Passes.Delay.Return.oddReturnPoints w := rfl

/-- A path `A ++ D ++ B`: `A` above the cut ending above, `D` a run whose first cell is above and
whose last cell is below, `B` below the cut. -/
theorem chain_ADB {A D B : List Pt} (hA : ∀ q ∈ A, 13 ≤ q.2.1) (hD : List.IsChain CutAdj D)
    (hB : ∀ q ∈ B, q.2.1 ≤ 12) {d₀ d₁ : Pt} (h0 : D.head? = some d₀)
    (h1 : D.getLast? = some d₁)
    (h0' : 13 ≤ d₀.2.1) (h1' : d₁.2.1 ≤ 12) : List.IsChain CutAdj (A ++ D ++ B) := by
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨isChain_above A hA, hD,
    fun x hx y hy => ?_⟩, isChain_below B hB, fun x hx y hy => ?_⟩
  · rw [h0, Option.mem_def, Option.some.injEq] at hy
    rw [hy] at h0'
    exact cutAdj_above (hA x (List.mem_of_getLast? hx)) h0'
  · rw [getLast?_append_some h1, Option.mem_def, Option.some.injEq] at hx
    rw [hx] at h1'
    exact cutAdj_below h1' (hB y (List.mem_of_mem_head? hy))

theorem chain_return (p : Parity) (w : Bool) : List.IsChain CutAdj (returnPoints p w) := by
  cases p
  · rw [returnPoints_even, even_pieces]
    exact chain_ADB (by cases w <;> decide) (isChain_down 3 17 3 17) (by decide)
      (d₀ := (3, 17, 3)) (d₁ := (3, 1, 3)) (by decide) (by decide) (by decide) (by decide)
  · rw [returnPoints_odd, odd_pieces]
    exact chain_ADB (by cases w <;> decide) (isChain_down 5 18 3 18) (by decide)
      (d₀ := (5, 18, 3)) (d₁ := (5, 1, 3)) (by decide) (by decide) (by decide) (by decide)

theorem finRange_returnPoint (p : Parity) (w : Bool) :
    (List.finRange (returnPoints p w).length).map (returnPoint p w) = returnPoints p w := by
  first
    | exact List.finRange_map_get (returnPoints p w)
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp [returnPoint])

theorem mem_postR {p : Parity} {w : Bool} {i : Fin (returnPoints p w).length} {d : Pt}
    (hd : d ∈ postR p w i) :
    crossesDown p w i = true ∧ d = (if p = .odd then 5 else 3, sourceStoreY w, 3) := by
  unfold postR at hd
  cases hc : crossesDown p w i
  · rw [hc] at hd
    simp at hd
  · rw [hc] at hd
    exact ⟨rfl, List.mem_singleton.mp hd⟩

theorem chain_store (p : Parity) (b w : Bool) : List.IsChain CutAdj (storeC p b w) := by
  have hY := storeY_ge w
  refine isChain_ins (by omega) cellL (preS p w) (fun _ => []) ?_ ?_ _ ?_
  · intro m hm
    simp only [List.append_nil, preS] at hm
    split_ifs at hm with h
    · change 14 ≤ m.1 1
      rw [h]
      change 14 ≤ sourceStoreY w
      omega
    · exact absurd rfl hm
  · intro m d hd
    simp only [List.append_nil, preS] at hd
    split_ifs at hd
    · rw [List.mem_singleton] at hd
      rw [hd]
      change 13 ≤ sourceStoreY w
      omega
    · simp at hd
  · have h := chain_rawStore p b w
    rw [← rawStore_cells] at h
    rwa [List.isChain_map] at h

theorem chain_ret (p : Parity) (w : Bool) : List.IsChain CutAdj (retC p w) := by
  have hY := storeY_ge w
  refine isChain_ins (by omega) (returnPoint p w) (fun _ => []) (postR p w) ?_ ?_ _ ?_
  · intro i hi
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hi
    simp only [List.nil_append] at hd
    have h := (mem_postR hd).1
    simp only [crossesDown, decide_eq_true_eq] at h
    have := h.1
    omega
  · intro i d hd
    simp only [List.nil_append] at hd
    rw [(mem_postR hd).2]
    change 13 ≤ sourceStoreY w
    omega
  · have h := chain_return p w
    rw [← finRange_returnPoint] at h
    rwa [List.isChain_map] at h

/-- **Every crossing of the cut by the unsheared station is a unit `y`-step.** -/
theorem chain_cells (p : Parity) (b w : Bool) :
    List.IsChain CutAdj ((stationPieceL p b w).map cellL) := by
  rw [cells_eq]
  have hst := chain_store p b w
  have hrt := chain_ret p w
  have hstne : storeC p b w ≠ [] := by
    obtain ⟨t, ht⟩ := rawStore_head p b w
    have hm : nsP (sourceStoreY w) (cellL (pos 0 (sourceStartY b) 0, t)) ∈ storeC p b w := by
      unfold storeC
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_mem_head? ht, by simp⟩
    exact List.ne_nil_of_mem hm
  have hrtne : retC p w ≠ [] := by
    have hm :
        nsP (sourceStoreY w) (returnPoint p w ⟨0, returnPoints_pos p w⟩) ∈ retC p w := by
      unfold retC
      exact List.mem_flatMap.mpr ⟨⟨0, returnPoints_pos p w⟩, List.mem_finRange _, by simp⟩
    exact List.ne_nil_of_mem hm
  have hloL : (loC p).getLast? = some (7, 1, 0) := by cases p <;> rfl
  -- reader ++ store
  have h1 : List.IsChain CutAdj (readerC b ++ storeC p b w) :=
    List.isChain_append.mpr ⟨isChain_below _ (reader_below b), hst, fun x hx y hy =>
      cutAdj_below (reader_below b x (List.mem_of_getLast? hx)) (store_head_below p b w y hy)⟩
  -- return ++ LO tail
  have h2 : List.IsChain CutAdj (retC p w ++ loC p) :=
    List.isChain_append.mpr ⟨hrt, isChain_below _ (lo_below p), fun x hx y hy =>
      cutAdj_below (ret_last_below p w x hx) (lo_below p y (List.mem_of_mem_head? hy))⟩
  have h3 : List.IsChain CutAdj (readerC b ++ storeC p b w ++ (retC p w ++ loC p)) :=
    List.isChain_append.mpr ⟨h1, h2, fun x hx y hy => by
      rw [getLast?_append_some (List.getLast?_eq_some_getLast hstne)] at hx
      have hx' : x ∈ (storeC p b w).getLast? := by
        rw [List.getLast?_eq_some_getLast hstne]
        exact hx
      exact cutAdj_above (store_last_above p b w x hx')
        (ret_head_above p w y (by
          rw [List.head?_append_of_ne_nil _ hrtne] at hy
          exact hy))⟩
  have h4 : List.IsChain CutAdj
      (readerC b ++ storeC p b w ++ (retC p w ++ loC p) ++ guideC) :=
    List.isChain_append.mpr ⟨h3, isChain_below _ guide_below, fun x hx y hy =>
      cutAdj_below
        (by
          rw [getLast?_append_some (getLast?_append_some hloL), Option.mem_def,
            Option.some.injEq] at hx
          rw [← hx]
          decide)
        (guide_below y (List.mem_of_mem_head? hy))⟩
  exact List.isChain_append.mpr ⟨h4, .singleton _, fun x hx y hy => by
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]
    exact cutAdj_below (guide_below x (mem_of_getLast?_append guideC_ne hx)) (by decide)⟩

theorem cover_rawStore (p : Parity) (b w : Bool) :
    Covers ((rawStorePieceL p b w).map cellL) (rawStoreB p b w) := by
  rw [rawStore_cells]
  exact ((covers_points _).append (covers_upF _ _ _ _)).append (covers_points _)

theorem cover_return (p : Parity) (w : Bool) : Covers (returnPoints p w) (rawReturnB p w) := by
  cases p
  · rw [returnPoints_even, even_pieces]
    exact ((covers_points _).append (covers_down 3 17 3 17)).append (covers_points _)
  · rw [returnPoints_odd, odd_pieces]
    exact ((covers_points _).append (covers_down 5 18 3 18)).append (covers_points _)

theorem cover_store (p : Parity) (b w : Bool) :
    Covers (storeC p b w) ((rawStoreB p b w).map (nsB (sourceStoreY w)) ++
      [((storeX p, sourceStoreY w, 2), (storeX p, sourceStoreY w, 2))]) := by
  refine covers_ins (sourceStoreY w) cellL (preS p w) (fun _ => []) _ (cover_rawStore p b w) ?_
  intro m _ d hd
  simp only [List.append_nil, preS] at hd
  split_ifs at hd
  · rw [List.mem_singleton] at hd
    rw [hd]
    exact ⟨_, List.mem_singleton_self _, inBox_self _⟩
  · simp at hd

theorem cover_ret (p : Parity) (w : Bool) :
    Covers (retC p w) ((rawReturnB p w).map (nsB (sourceStoreY w)) ++
      [((if p = .odd then 5 else 3, sourceStoreY w, 3),
        (if p = .odd then 5 else 3, sourceStoreY w, 3))]) := by
  refine covers_ins (sourceStoreY w) (returnPoint p w) (fun _ => []) (postR p w) _ ?_ ?_
  · rw [finRange_returnPoint]
    exact cover_return p w
  · intro i _ d hd
    simp only [List.nil_append] at hd
    rw [(mem_postR hd).2]
    exact ⟨_, List.mem_singleton_self _, inBox_self _⟩

/-- **The unsheared station cells lie in the station boxes.** -/
theorem cover_cells (p : Parity) (b w : Bool) :
    Covers ((stationPieceL p b w).map cellL) (stBoxes p b w) := by
  rw [cells_eq]
  exact ((((covers_points _).append (cover_store p b w)).append
    ((cover_ret p w).append (covers_points _))).append cover_guide).append (covers_single _)

/-- **The station cells lie in the sheared station boxes.** -/
theorem ents_cover (p : Parity) (b w : Bool) :
    Covers ((ents p b w).map Ent.c) (shearBoxes (stBoxes p b w)) := by
  rw [ents_shear]
  exact covers_shear (isChain_step (chain_cells p b w)) (cover_cells p b w)

end Tile.Construction.Passes.Lift.Lift1StationShear



end

-- source: Tile.Construction.Passes.Fup.Cells
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Cells

open Tile.Construction.Passes.Lift.Lift1J (Pt P3)

open Tile.Geometry.Segments (Covers InReg BoxIn InBox region_of_covers)

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR cellR annotateR_cells TR LoR WR HR eT eLo eW eH boxT boxLo boxW boxH coverT coverLo coverW coverH)

/-- The cells of the reset tail and its fork are covered by `boxT`. -/
theorem coverTR : Covers (TR.map cellR) boxT := by
  rw [← annotateR_cells (31, 1, 0) TR]
  exact coverT

/-- The cells of a segment (lower path and west chain) are covered by its boxes. -/
theorem coverSeg (east : Bool) : Covers ((LoR east ++ WR).map cellR) (boxLo east ++ boxW) := by
  rw [List.map_append, ← annotateR_cells (31, 8, 5) (LoR east), ← annotateR_cells (30, 8, 5) WR]
  exact (coverLo east).append coverW

/-- The cells of the head are covered by `boxH`. -/
theorem coverHR : Covers (HR.map cellR) boxH := by
  rw [← annotateR_cells (-1, 8, 5) HR]
  exact coverH

/-- **The reset tail and its fork** lie in `x ∈ [31, 32]`. -/
theorem TR_slab : ∀ q ∈ TR.map cellR, InReg 31 32 (-1) 25 (-1) 18 q :=
  region_of_covers coverTR (by decide +kernel)

/-- **A segment (lower path and west chain)** lies in `x ∈ [-1, 32]`. -/
theorem seg_slab (east : Bool) :
    ∀ q ∈ (LoR east ++ WR).map cellR, InReg (-1) 32 (-1) 25 (-1) 18 q :=
  region_of_covers (coverSeg east) (by cases east <;> decide +kernel)

/-- **The head** lies in `x ∈ [-3, 1]`. -/
theorem HR_slab : ∀ q ∈ HR.map cellR, InReg (-3) 1 (-1) 25 (-1) 18 q :=
  region_of_covers coverHR (by decide +kernel)

open Tile.Geometry.Shear (shP shear shearGo getLast?_append_some)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned axisSegment_last polyline_last)

open Tile.Construction.Passes.Lift.PolylineShear (isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (headCorners lowerCorners)

open Tile.Geometry.Segments (covers_single)

open Tile.Construction.Passes.Lift.Lift1J (Parity MoveL ents stationL)

open Tile.Construction.Passes.Lift.Lift1StationShear (cellL annotate_cells ents_cover stBoxes)

/-- The cells of a station are covered by its sheared boxes. -/
theorem coverSt (p : Parity) (b w : Bool) :
    Covers ((stationL p b w).map cellL) (Tile.Geometry.Shear.shearBoxes (stBoxes p b w)) := by
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w)]
  exact ents_cover p b w

/-- **A station** lies in `x ∈ [-1, 31]`. -/
theorem station_slab (p : Parity) (b w : Bool) :
    ∀ q ∈ (stationL p b w).map cellL, InReg (-1) 31 (-1) 25 (-1) 18 q :=
  region_of_covers (coverSt p b w) (by cases p <;> cases b <;> cases w <;> decide +kernel)

open Tile.Construction.Passes.Lift.Lift1StationShear (ents_shear cells_eq rawStore_cells storeC termC)

open Tile.Geometry.Shear (nsP)

open Tile.Geometry.Shear (crossDown crossUp Step bridge_up_cells bridge_down_cells isChain_step isChain_of_forall isChain_flatMap nsP_side map_finRange_val)

open Tile.Construction.Passes.Lift.Lift1StationShear (chain_cells cover_cells cover_ret cover_guide readerC loC guideC retC startC runC preS reader_below start_below term_above storeY_ge)

end Tile.Construction.Passes.Fup.Cells



end

-- source: Tile.Construction.Passes.Fup.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.Tables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Tables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

theorem shiftEntries_zero : ∀ l : List Entry, shiftEntries 0 l = l
  | [] => rfl
  | e :: l => congrArg (e :: ·) (shiftEntries_zero l)

@[simp] theorem shiftEntry_cell (n : ℕ) (e : Entry) : (shiftEntry n e).cell = e.cell := (rfl)

@[simp] theorem shiftEntry_row (n : ℕ) (e : Entry) : (shiftEntry n e).row = e.row + n := (rfl)

theorem shiftEntries_eq_map (n : ℕ) (l : List Entry) :
    shiftEntries n l = l.map (shiftEntry n) := (rfl)

theorem cells_shiftEntries (n : ℕ) (l : List Entry) :
    (shiftEntries n l).map Entry.cell = l.map Entry.cell := by
  rw [shiftEntries_eq_map, List.map_map]
  rfl

theorem mem_shiftEntries {n : ℕ} {l : List Entry} {e : Entry} (h : e ∈ shiftEntries n l) :
    ∃ e' ∈ l, shiftEntry n e' = e := by
  rw [shiftEntries_eq_map] at h
  exact List.mem_map.mp h

/-- A cell fact of every entry transports along the row shift. -/
theorem forall_shiftEntries {n : ℕ} {l : List Entry} {P : Cell → Prop}
    (h : ∀ e ∈ l, P e.cell) : ∀ e ∈ shiftEntries n l, P e.cell := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_shiftEntries he
  exact h e' he'

theorem stationTable_shift (j : Fin 9) (p b : Bool) :
    stationTable j p b = shiftEntries (876 * j.val) (stationTable 0 p b) := by
  obtain ⟨j, hj⟩ := j
  cases p <;> cases b <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem firstTable_shift (j : Fin 9) (p : Bool) :
    firstTable j p = shiftEntries (876 * j.val) (firstTable 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

/-- Placing a typed move by `entOf 0` keeps its cell. -/
theorem cells_entOf0 {α : Type} (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab)
    (L : List (Position 3 × PhysicalTile 3 α)) :
    (L.map (Tile.Construction.Passes.Fup.TypedTables.entOf 0 g)).map Entry.cell =
      L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, Tile.Construction.Passes.Fup.TypedTables.entOf,
    Entry.cell, Tile.Construction.Passes.Lift.Lift1J.P3, Int.add_zero]

/-- **The pass-0 station cells are the station's cells.** -/
theorem stationTable_cells0 (p b : Bool) :
    (stationTable 0 p b).map Entry.cell =
      (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) b b).map
          Tile.Construction.Passes.Lift.Lift1StationShear.cellL := by
  cases p <;> cases b
  all_goals exact cells_entOf0 _ _

/-- A pass-0 station cell is a station cell. -/
theorem stationTable_mem0 {p b : Bool} {e : Entry} (he : e ∈ stationTable 0 p b) :
    e.cell ∈ (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) b b).map
        Tile.Construction.Passes.Lift.Lift1StationShear.cellL := by
  rw [← stationTable_cells0 p b]
  exact List.mem_map_of_mem he

theorem stationTable_extent_one : ∀ (p b : Bool),
    ∀ e ∈ stationTable 0 p b, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 31 := by
  intro p b e he
  have h := Tile.Construction.Passes.Fup.Cells.station_slab _ b b e.cell (stationTable_mem0 he)
  simp only [Tile.Geometry.Segments.InReg] at h
  omega

theorem stationTable_extent : ∀ (j : Fin 9) (p b : Bool),
    ∀ e ∈ stationTable j p b, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 31 := by
  intro j p b
  rw [stationTable_shift j p b]
  exact forall_shiftEntries (P := fun c => -1 ≤ c.1 ∧ c.1 ≤ 31) (stationTable_extent_one p b)

end Tile.Construction.Passes.Fup.Tables



end

-- source: Tile.Construction.Passes.Fup.RouteTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

theorem segEastRaw_shift (j : Fin 9) (p : Bool) :
    segEastRaw j p = shiftEntries (876 * j.val) (segEastRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem segWestRaw_shift (j : Fin 9) (p : Bool) :
    segWestRaw j p = shiftEntries (876 * j.val) (segWestRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem headRaw_shift (j : Fin 9) (p : Bool) :
    headRaw j p = shiftEntries (876 * j.val) (headRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem shiftEntries_map_shiftX (n : ℕ) (dx : ℤ) (l : List Entry) :
    (shiftEntries n l).map (shiftX dx) = shiftEntries n (l.map (shiftX dx)) := by
  rw [shiftEntries_eq_map, shiftEntries_eq_map, List.map_map, List.map_map]
  rfl

theorem prefixTable_shift (j : Fin 9) (p : Bool) :
    prefixTable j p = shiftEntries (876 * j.val) (prefixTable 0 p) := by
  unfold prefixTable
  rw [firstTable_shift j p, shiftEntries_map_shiftX]

theorem segTable_shift (j : Fin 9) (p east : Bool) :
    segTable j p east = shiftEntries (876 * j.val) (segTable 0 p east) := by
  cases east
  · show (segWestRaw j p).map (shiftX 31) = shiftEntries _ ((segWestRaw 0 p).map (shiftX 31))
    rw [segWestRaw_shift j p, shiftEntries_map_shiftX]
  · show (segEastRaw j p).map (shiftX 31) = shiftEntries _ ((segEastRaw 0 p).map (shiftX 31))
    rw [segEastRaw_shift j p, shiftEntries_map_shiftX]

theorem headTable_shift (j : Fin 9) (p : Bool) :
    headTable j p = shiftEntries (876 * j.val) (headTable 0 p) := by
  unfold headTable
  rw [headRaw_shift j p, shiftEntries_map_shiftX]

/-- Placing a typed move by `entOf dx` and shifting back by `-dx` keeps its cell. -/
theorem cell_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (m) :
    Entry.cell (shiftX sx (Tile.Construction.Passes.Fup.TypedTables.entOf dx g m)) =
      Tile.Construction.Passes.Lift.Lift1J.P3 m.1 := by
  simp only [Tile.Construction.Passes.Fup.TypedTables.entOf, shiftX, Entry.cell,
    Tile.Construction.Passes.Lift.Lift1J.P3]
  congr 1
  omega

/-- The cells of a list of placed and shifted-back typed moves. -/
theorem cells_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (L : List _) :
    ((L.map (Tile.Construction.Passes.Fup.TypedTables.entOf dx g)).map (shiftX sx)).map
      Entry.cell = L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  exact List.map_congr_left fun m _ => cell_entOf dx sx hs g m

/-- **The pass-0 prefix cells are the reset tail's cells.** -/
theorem prefixTable_cells0 (p : Bool) :
    (prefixTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf (-31) 31 (by decide) _ _
  · exact cells_entOf (-31) 31 (by decide) _ _

/-- **The pass-0 segment cells are the segment piece's cells.** -/
theorem segTable_cells0 (p east : Bool) :
    (segTable 0 p east).map Entry.cell =
      (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR east ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p <;> cases east
  all_goals exact cells_entOf (-31) 31 (by decide) _ _

/-- **The pass-0 head cells are the head piece's cells.** -/
theorem headTable_cells0 (p : Bool) :
    (headTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf 1 (-1) (by decide) _ _
  · exact cells_entOf 1 (-1) (by decide) _ _

/-- A pass-0 cell bound read off a piece slab. -/
theorem slab_of_cells {T : List Entry} {L : List Tile.Construction.Passes.Lift.Lift1J.Pt}
    {x0 x1 y0 y1 z0 z1 : ℤ}
    (hT : T.map Entry.cell = L) (hL : ∀ q ∈ L, Tile.Geometry.Segments.InReg x0 x1 y0 y1 z0 z1 q) :
    ∀ e ∈ T, Tile.Geometry.Segments.InReg x0 x1 y0 y1 z0 z1 e.cell := by
  intro e he
  exact hL _ (hT ▸ List.mem_map.mpr ⟨e, he, rfl⟩)

theorem segTable_x_one : ∀ (p east : Bool),
    ∀ e ∈ segTable 0 p east, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro p east e he
  have h := slab_of_cells (segTable_cells0 p east) (Tile.Construction.Passes.Fup.Cells.seg_slab
      east) e he
  simp only [Tile.Geometry.Segments.InReg] at h
  omega

/-- Segment cells: `-1 ≤ x ≤ 32`. -/
theorem segTable_x : ∀ (j : Fin 9) (p east : Bool),
    ∀ e ∈ segTable j p east, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro j p east
  rw [segTable_shift j p east]
  exact forall_shiftEntries (P := fun c => -1 ≤ c.1 ∧ c.1 ≤ 32) (segTable_x_one p east)

end Tile.Construction.Passes.Fup.RouteTables



end

-- source: Tile.Construction.Passes.Fup.PassTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PassTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

theorem prefix_x_one : ∀ (p : Bool),
    ∀ e ∈ prefixTable 0 p ++ [prefixExit 0 p], 31 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro p e he
  rcases List.mem_append.mp he with he | he
  · have h := slab_of_cells (prefixTable_cells0 p) Tile.Construction.Passes.Fup.Cells.TR_slab e he
    simp only [Tile.Geometry.Segments.InReg] at h
    omega
  · rw [List.mem_singleton.mp he]
    show (31 : ℤ) ≤ 31 ∧ (31 : ℤ) ≤ 32
    exact ⟨by omega, by omega⟩

theorem prefix_x : ∀ (j : Fin 9) (p : Bool),
    ∀ e ∈ prefixTable j p ++ [prefixExit j p], 31 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro j p e he
  rcases List.mem_append.mp he with h | h
  · rw [prefixTable_shift j p] at h
    obtain ⟨e₀, he₀, rfl⟩ := mem_shiftEntries h
    exact prefix_x_one p e₀ (List.mem_append_left _ he₀)
  · rw [List.mem_singleton] at h
    subst h
    exact prefix_x_one p (prefixExit 0 p) (List.mem_append_right _ (List.mem_singleton_self _))

theorem head_x_one : ∀ (p : Bool),
    ∀ e ∈ headTable 0 p, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 1 := by
  intro p e he
  have h := slab_of_cells (headTable_cells0 p) Tile.Construction.Passes.Fup.Cells.HR_slab e he
  simp only [Tile.Geometry.Segments.InReg] at h
  omega

theorem head_x : ∀ (j : Fin 9) (p : Bool),
    ∀ e ∈ headTable j p, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 1 := by
  intro j p
  rw [headTable_shift j p]
  exact forall_shiftEntries (P := fun c => -3 ≤ c.1 ∧ c.1 ≤ 1) (head_x_one p)

theorem stationTable_cells (j : Fin 9) (p b : Bool) :
    (stationTable j p b).map Entry.cell = (stationTable 0 p b).map Entry.cell := by
  rw [stationTable_shift j p b, cells_shiftEntries]

theorem prefixTable_cells (j : Fin 9) (p : Bool) :
    (prefixTable j p).map Entry.cell = (prefixTable 0 p).map Entry.cell := by
  rw [prefixTable_shift j p, cells_shiftEntries]

theorem segTable_cells (j : Fin 9) (p east : Bool) :
    (segTable j p east).map Entry.cell = (segTable 0 p east).map Entry.cell := by
  rw [segTable_shift j p east, cells_shiftEntries]

theorem headTable_cells (j : Fin 9) (p : Bool) :
    (headTable j p).map Entry.cell = (headTable 0 p).map Entry.cell := by
  rw [headTable_shift j p, cells_shiftEntries]

end Tile.Construction.Passes.Fup.PassTables



end

-- source: Tile.Construction.Passes.Fup.SeamTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.SeamTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.PassTables

theorem pieceOf_x (j : Fin 9) (p : Bool) (a : PieceId) :
    ∀ e ∈ pieceOf j p a, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro e he
  cases a with
  | st0 => have := stationTable_extent j p false e he; omega
  | st1 => have := stationTable_extent j p true e he; omega
  | pre => have := prefix_x j p e (List.mem_append_left _ he); omega
  | segW => have := segTable_x j p false e he; omega
  | segE => have := segTable_x j p true e he; omega
  | head => have := head_x j p e he; omega

end Tile.Construction.Passes.Fup.SeamTables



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

end Good

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem segsM_fst : ∀ k, (segsM k).map Prod.fst = (segsC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [segsM, segsC, List.map_append, List.map_append, segsM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (m : ℕ) : (routeM m).map Prod.fst = (cellsM m).map P := by
  simp only [routeM, cellsM, headM, List.map_append, segsM_fst, List.map_map]
  rfl

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Joint

variable {L' : Type} [DecidableEq L']

theorem routeM_eq (m : ℕ) : routeM m = bodyM m ++ [toMove (sh 0) luEntry] := by
  simp [routeM, bodyM, headM]

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment axisSegment_inBox polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



end

-- source: Tile.Construction.Return.RetSep
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetSep

open Tile.Construction.Passes.Out.BtermLiftJ

/-- A cell of the return over `m + 1` stations (its head included), by piece. -/
theorem cell_cases (m : ℕ) (c : Pt) (h : c ∈ cellsM m ++ [headCell m]) :
    (∃ a ∈ G0, c = a + sh (m + 1)) ∨ (∃ k, 1 ≤ k ∧ k ≤ m ∧ ∃ a ∈ G1, c = a + sh k) ∨
      (∃ a ∈ G2, c = a + sh 0) := by
  simp only [cellsM, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | h | ⟨a, ha, rfl⟩) | rfl)
  · exact Or.inl ⟨a, by simp [G0, ha], rfl⟩
  · exact Or.inl ⟨a, by simp [G0, ha], rfl⟩
  · obtain ⟨j, h1, h2, a, ha, rfl⟩ := mem_segsC h
    exact Or.inr (Or.inl ⟨j, h1, h2, a, ha, rfl⟩)
  · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
  · exact Or.inl ⟨(0, 2, 0), by simp [G0], by simp [headCell]⟩

theorem y0 : ∀ a ∈ G0, 2 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by decide

theorem y1 : ∀ a ∈ G1, 2 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by decide

theorem y2 : ∀ a ∈ G2, 2 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by decide

/-- **The return's `y`-band**: every cell (head included) lies in rows `2 … 25` of its leg. -/
theorem ret_y (m : ℕ) : ∀ c ∈ cellsM m ++ [headCell m], 2 ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  intro c hc
  rcases cell_cases m c hc with ⟨a, ha, rfl⟩ | ⟨k, -, -, a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have := y0 a ha; simpa [sh] using this
  · have := y1 a ha; simpa [sh] using this
  · have := y2 a ha; simpa [sh] using this

end Tile.Construction.Return.RetSep



end

-- source: Tile.Construction.Select.SlotGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.Level (toPt slotPts)

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

/-- **The odd station slots after the elbow are the polyline through the odd corners.** -/
theorem odd_elbow_points (b bp : Bool) :
    (elbowSlots (BF0o.data.slots b bp)).map (fun s => toPt s.1) =
      polyline (stationCorners true b bp) :=
  slotPts_polyline true b bp

theorem mem_points {l : List Slot} {cs : List Segments.Pt}
    (hl : l.map (fun s => toPt s.1) = polyline cs) {x : Slot} (hx : x ∈ l) :
    toPt x.1 ∈ polyline cs := by
  rw [← hl]
  exact List.mem_map_of_mem hx

theorem storeMatch_pos {a b c : Slot} (h : storeMatch a b c = true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 := by
  unfold storeMatch at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.1.1.2⟩

theorem elbowSlots_match {a b c : Slot} {rest : List Slot} (h : storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) =
      (a.1, saKind a.2.1, a.2.2) :: (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
        (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by
  rw [elbowSlots, if_pos h]

theorem elbowSlots_skip {a b c : Slot} {rest : List Slot} (h : ¬ storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) = a :: elbowSlots (b :: c :: rest) := by
  rw [elbowSlots, if_neg h]

/-- **Every raw slot takes its `x` from one elbowed slot and its `y`, `z` from another.**  The
first store triple `SA, SA2, SB` (`SA2 = SA - x`, `SB = SA - x + z`) becomes `SA, SA + z, SB`;
so `SA2 = (SB.x, SA.y, SA.z)`, and every other slot is kept. -/
theorem raw_coords : ∀ (l : List Slot) (x : Slot), x ∈ l →
    ∃ a ∈ elbowSlots l, ∃ c ∈ elbowSlots l, x.1 0 = c.1 0 ∧ x.1 1 = a.1 1 ∧ x.1 2 = a.1 2
  | [], x, hx => absurd hx List.not_mem_nil
  | [_], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | [_, _], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, x, hx => by
      by_cases h : storeMatch a b c = true
      · obtain ⟨hb, hc⟩ := storeMatch_pos h
        rw [elbowSlots_match h]
        have ha' : (a.1, saKind a.2.1, a.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := List.mem_cons_self
        have hc' : (c.1, sbKind b.2.1 c.2.1, c.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by simp
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, ha', _, ha', rfl, rfl, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨_, ha', _, hc', ?_, ?_, ?_⟩
          · simp [hb, hc, pos]
          · simp [hb, pos]
          · simp [hb, pos]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hc', _, hc', rfl, rfl, rfl⟩
        · exact ⟨x, by simp [hx], x, by simp [hx], rfl, rfl, rfl⟩
      · rw [elbowSlots_skip h]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl, rfl⟩
        · obtain ⟨a', ha', c', hc', h0, h1, h2⟩ := raw_coords (b :: c :: rest) x hx
          exact ⟨a', List.mem_cons_of_mem _ ha', c', List.mem_cons_of_mem _ hc', h0, h1, h2⟩

/-- **Every elbowed slot has the `y` of a raw slot** (the elbow cell `SA + z` that of `SA`). -/
theorem elbow_y : ∀ (l : List Slot) (p : Slot), p ∈ elbowSlots l → ∃ q ∈ l, q.1 1 = p.1 1
  | [], p, hp => absurd hp List.not_mem_nil
  | [_], p, hp => ⟨p, hp, rfl⟩
  | [_, _], p, hp => ⟨p, hp, rfl⟩
  | a :: b :: c :: rest, p, hp => by
      by_cases h : storeMatch a b c = true
      · rw [elbowSlots_match h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨a, List.mem_cons_self, ?_⟩
          simp [Pi.add_apply, pos]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨c, by simp, rfl⟩
        · exact ⟨p, by simp [hp], rfl⟩
      · rw [elbowSlots_skip h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hy⟩ := elbow_y (b :: c :: rest) p hp
          exact ⟨q, List.mem_cons_of_mem _ hq, hy⟩

/-- The even station corners lie in `[-1, 31] × [-1, 19] × [0, 7]`. -/
theorem even_corners (b bp : Bool) :
    ∀ c ∈ stationCorners false b bp, InReg (-1) 31 (-1) 19 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- The odd station corners lie in `[-1, 31] × [-1, 20] × [0, 7]`. -/
theorem odd_corners (b bp : Bool) :
    ∀ c ∈ stationCorners true b bp, InReg (-1) 31 (-1) 20 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- **Every even slot lies in `[-1, 31] × [-1, 19] × [0, 7]`.** -/
theorem even_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 19 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 :=
  SegmentCorners.polyline_inReg (even_corners b bp) _ (mem_points (even_points b bp) hx)

/-- **Every raw odd slot lies in `[-1, 31] × [-1, 20] × [0, 7]`.** -/
theorem odd_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF0o.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  obtain ⟨a, ha, c, hc, h0, h1, h2⟩ := raw_coords _ x hx
  have hA := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) ha)
  have hC := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) hc)
  simp only [InReg, toPt] at hA hC
  omega

theorem even_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners false false bp) := by
  cases bp <;> decide +kernel

theorem odd_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners true false bp) := by
  cases bp <;> decide +kernel

/-- **An even shape reading `0` has a slot at `y = -1`.** -/
theorem even_ym1 (bp : Bool) : ∃ x ∈ BF.data.slots false bp, x.1 1 = -1 := by
  have h := even_ym1_point bp
  rw [← even_points] at h
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
  refine ⟨x, hx, ?_⟩
  have := congrArg (fun q : Segments.Pt => q.2.1) hxe
  simpa [toPt] using this

/-- **A raw odd shape reading `0` has a slot at `y = -1`.** -/
theorem odd_ym1 (bp : Bool) : ∃ x ∈ BF0o.data.slots false bp, x.1 1 = -1 := by
  have h := odd_ym1_point bp
  rw [← odd_elbow_points] at h
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := elbow_y _ p hp
  refine ⟨q, hq, ?_⟩
  have := congrArg (fun r : Segments.Pt => r.2.1) hpe
  simp only [toPt] at this
  omega

end Tile.Construction.Select.SlotGeometry



end

-- source: Tile.Construction.Chain.LiftOutBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.LiftOutBox

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Choice

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Model.Scale (Pt)

/-- The two shape checks read only the shapes. -/
theorem slotsB_congr {D E : Data} (h : D.slots = E.slots) :
    (slotsBoxB D && slotsYm1B D) = (slotsBoxB E && slotsYm1B E) := by
  unfold slotsBoxB slotsYm1B
  rw [h]

/-- The slot box check from a bound on every slot. -/
theorem slotsBoxB_of {D : Data}
    (h : ∀ b bp : Bool, ∀ x ∈ D.slots b bp,
      -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7) :
    slotsBoxB D = true := by
  unfold slotsBoxB
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  intro b _ bp _ x hx
  exact h b bp x hx

/-- The `y = -1` check from a slot at `y = -1` in each shape reading `0`. -/
theorem slotsYm1B_of {D : Data} (h : ∀ bp : Bool, ∃ x ∈ D.slots false bp, x.1 1 = -1) :
    slotsYm1B D = true := by
  unfold slotsYm1B
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro bp _
  exact h bp

/-- The tables of sides `1`, `2`, `3` have the shapes of the side-`0` table of their parity
(`Tile.Construction.Family.SelectStock`), so the check is made on `BF` and `BF0o` only, whose slot
positions are read off the station corners (`Tile.Construction.Select.SlotGeometry`). -/
theorem bfData_slots : bfData.all (fun D => slotsBoxB D && slotsYm1B D) = true := by
  have he :
      (slotsBoxB Tile.Construction.Select.Select.BF.data &&
          slotsYm1B Tile.Construction.Select.Select.BF.data) = true := by
    rw [Bool.and_eq_true]
    refine ⟨slotsBoxB_of fun b bp x hx => ?_, slotsYm1B_of
        Tile.Construction.Select.SlotGeometry.even_ym1⟩
    have := Tile.Construction.Select.SlotGeometry.even_slot_box b bp x hx
    omega
  have ho :
      (slotsBoxB Tile.Construction.Select.Select.BF0o.data &&
          slotsYm1B Tile.Construction.Select.Select.BF0o.data) = true := by
    rw [Bool.and_eq_true]
    exact ⟨slotsBoxB_of Tile.Construction.Select.SlotGeometry.odd_slot_box,
      slotsYm1B_of Tile.Construction.Select.SlotGeometry.odd_ym1⟩
  rw [List.all_eq_true]
  intro D hD
  simp only [bfData, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he
  · exact ho
  · exact (slotsB_congr BF1e.slots_eq).trans he
  · exact (slotsB_congr BF1o.slots_eq).trans ho
  · exact (slotsB_congr BF2e.slots_eq).trans he
  · exact (slotsB_congr BF2o.slots_eq).trans ho
  · exact (slotsB_congr BF3e.slots_eq).trans he
  · exact (slotsB_congr BF3o.slots_eq).trans ho

theorem slotsBox_mem {D : Data} (hD : slotsBoxB D = true) (b bp : Bool) {x : Slot}
    (hx : x ∈ D.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  simp only [slotsBoxB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hD
  cases b <;> cases bp
  · exact (by have := hD.1.1 x hx; tauto)
  · exact (by have := hD.1.2 x hx; tauto)
  · exact (by have := hD.2.1 x hx; tauto)
  · exact (by have := hD.2.2 x hx; tauto)

end Tile.Construction.Chain.LiftOutBox



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Take.Last
section

set_option autoImplicit false

namespace Tile.Construction.Take.Last

open Tile.ATAM Tile.Geometry

section Geometry

open Tile.Construction.Select.Sites

open Tile.Construction.Chain.RetentionHome (Lz hz)

/-- Every in-range native station has `x ≤ -17`, `x ≥ -(32L+17) + 32·131`, `y = -a + 17`. -/
theorem commitNative_coords (n k : ℕ) (hk : k < siteCount n) :
    commitNative n k 1 = -(Tile.Construction.Model.Scale.radiusR5 n : ℤ) + 17 ∧ commitNative n k 2 =
        0 ∧
      -(32 * Lz n + 17) + 32 * 131 ≤ commitNative n k 0 ∧ commitNative n k 0 ≤ -17 := by
  have hle := siteBit_add_le_wordLength n (Tile.Construction.Model.Scale.widths n).1
      (Tile.Construction.Model.Scale.widths n).2 k hk
  have hL : Tile.Construction.Model.Scale.wordLengthR5 n =
      Tile.Construction.Model.Scale.wordLength n (Tile.Construction.Model.Scale.widths n).1
          (Tile.Construction.Model.Scale.widths n).2 := rfl
  rw [← hL] at hle
  have h131 : 131 ≤ siteBit n (Tile.Construction.Model.Scale.widths n).1 k := by
      unfold siteBit; omega
  simp only [commitNative, Tile.Construction.Model.Repr.selectCommitRel,
      Tile.Construction.Race.Generated.pos,
    Lz]
  refine ⟨by simp; ring, by simp, by simp; omega, by simp; omega⟩

theorem deep_rotQ {n : ℕ} {w : Position 3} (h : Deep n w) : Deep n (rotQ w) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Deep, rotQ, Tile.Construction.Race.Generated.pos]
  simp
  omega

theorem deep_rotQn {n : ℕ} (j : ℕ) {w : Position 3} (h : Deep n w) : Deep n (rotQn j w) := by
  unfold rotQn
  induction j % 4 generalizing w with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih (deep_rotQ h)

theorem commitNative_deep (n k : ℕ) (hk : k < siteCount n) : Deep n (commitNative n k) := by
  obtain ⟨hy, -, hx1, hx2⟩ := commitNative_coords n k hk
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hw := Tile.Construction.Chain.RetentionHome.width_lt_half n
  have ha : (Tile.Construction.Model.Scale.radiusR5 n : ℤ) = 17 * hz n + 57 := by
    have := (Tile.Construction.Model.Scale.scaleR5_closed_form n).1
    unfold hz; omega
  unfold Deep
  rw [hy]
  omega

theorem station_deep (n : ℕ) (d : Fin 4) (k : ℕ) (hk : k < siteCount n) :
    Deep n (rotQn d (commitNative n k)) :=
  deep_rotQn _ (commitNative_deep n k hk)

/-- **The centred coordinates of a station cell** are the rotated native cell. -/
theorem station_centred (n : ℕ) (q : Position 3) (d : Fin 4) (k : ℕ) (hk : k < siteCount n) :
    Tile.Construction.Model.ServiceModel.centred n q (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale n) q (station n d k)) =
      ((rotQn d (commitNative n k)) 0, (rotQn d (commitNative n k)) 1,
        (rotQn d (commitNative n k)) 2) := by
  have hb := station_bounded n d k hk
  simp only [Tile.Construction.Model.ServiceModel.centred, Blocks.cellOf, station]
  rw [blockOff_coe_of_bounded hb 0, blockOff_coe_of_bounded hb 1, blockOff_coe_of_bounded hb 2]
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

end Geometry

end Tile.Construction.Take.Last



end

-- source: Tile.Construction.Model.Witness
section

set_option autoImplicit false

namespace Tile.Construction.Model.Witness

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

universe u

variable {L : Type} [DecidableEq L]

namespace R5CodeData

variable {platform : TilePlatform 3 L} {index : PlatformTileIndex platform}
  {code : CanonicalTargetCode 2} {hcode : code.Valid}

end R5CodeData

section Demand

variable {SL TL : Type} [DecidableEq SL] [DecidableEq TL] {scale : ℕ+} {U : System 3 SL}

variable (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
  (slice : Blocks.SliceEmbedding 2 3)
  (M : R5Service.Model U (TileType 2 (GluePort TL))) (T : System 2 TL)

end Demand

section FiniteStep

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **The statewise principle with the step at finitely produced predecessors.**
Finite induction; the omega case picks the stage where the occupied cell
appeared and transports it by monotonicity.  No step out of a limit is used. -/
theorem statewise_of_finiteStep (S : System d Label)
    {P : S.State → Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hmono : System.StatewiseMonotone S P)
    (hseed : System.StatewiseHolds S P S.seedState)
    (hstep : ∀ (before : S.State), S.FiniteProduces S.seedState before →
      ∀ (p : Geometry.Position d) (tile : TileType d (GluePort Label))
        (hattach : S.CanAttach before p tile),
      System.StatewiseHolds S P before → P (S.attachState before p tile hattach) p tile)
    {assembly : S.State} (h : S.Producible assembly) :
    System.StatewiseHolds S P assembly := by
  have hfinite : ∀ {a : S.State}, S.FiniteProduces S.seedState a → System.StatewiseHolds S P a := by
    intro a ha
    change Relation.ReflTransGen S.OneStep S.seedState a at ha
    induction ha with
    | refl => exact hseed
    | @tail b c hb hone ih =>
        rcases (S.oneStep_iff_exists_canAttach b c).mp hone with ⟨position, tile, hattach, rfl⟩
        have hsub : Configuration.IsSubconfiguration b.1
            (S.attachState b position tile hattach).1 := by
          rw [S.attachState_val b position tile hattach]
          exact Configuration.isSubconfiguration_place hattach.2.1
        intro q value hvalue
        by_cases hq : q = position
        · subst hq
          rw [S.attachState_val b q tile hattach, Configuration.place_same] at hvalue
          rw [← Option.some.inj hvalue]
          exact hstep b hb q tile hattach ih
        · rw [S.attachState_val b position tile hattach,
            Configuration.place_of_ne _ _ hq] at hvalue
          exact hmono b _ hsub q value (ih q value hvalue)
  rcases h with hfin | ⟨run, hres⟩
  · exact hfinite hfin
  · subst hres
    intro q value hvalue
    rcases (run.limitRaw_eq_some_iff S q value).mp hvalue with ⟨stage, hstage⟩
    exact hmono _ _ (fun r w hw => run.stage_le_limitRaw S stage r w hw) q value
      (hfinite (System.omega_stage_finiteProduces S run stage) q value hstage)

variable {simulatorDim targetDim : ℕ} {scale : ℕ+} {TargetLabel : Type*}

/-- **A4 cleanliness from the seed and a finite-predecessor step**
(`DynamicalObligations.mapsCleanly_of_producible` with the step weakened to
finitely produced `before`, via `statewise_of_finiteStep` and
`blockNearRepresented_mono`). -/
theorem mapsCleanly_of_finiteStep
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort Label)) (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim Label)
    (hseed : System.StatewiseHolds S (Tile.Blocks.DynamicalObligations.BlockNearRepresented R slice
        S)
      S.seedState)
    (hstep : ∀ (before : S.State), S.FiniteProduces S.seedState before →
      ∀ (p : Geometry.Position simulatorDim)
        (tile : TileType simulatorDim (GluePort Label))
        (hattach : S.CanAttach before p tile),
      System.StatewiseHolds S (Tile.Blocks.DynamicalObligations.BlockNearRepresented R slice S)
          before →
        Tile.Blocks.DynamicalObligations.BlockNearRepresented R slice S
          (S.attachState before p tile hattach) p tile)
    {assembly : S.State} (hproducible : S.Producible assembly) :
    R.MapsCleanly slice assembly.1 :=
  Tile.Blocks.DynamicalObligations.mapsCleanly_of_statewise R slice S
    (statewise_of_finiteStep S (Tile.Blocks.DynamicalObligations.blockNearRepresented_mono R slice
        S)
      hseed hstep hproducible)

end FiniteStep

namespace R5Residuals

variable {platform : TilePlatform 3 L} {index : PlatformTileIndex platform}
  {code : CanonicalTargetCode 2} {hcode : code.Valid}

end R5Residuals

end Tile.Construction.Model.Witness

namespace Tile.Construction.Model.Witness

end Tile.Construction.Model.Witness



end

-- source: Tile.Construction.Passes.Fan.SegmentSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SegmentSeparation

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Construction.Passes.Fan.MiddlePolyline

theorem polyline_x_bounds (xs : List Pt) (lo hi : Int)
    (hcorner : ∀ q ∈ xs, lo ≤ q.1 ∧ q.1 ≤ hi) :
    ∀ q ∈ polyline xs, lo ≤ q.1 ∧ q.1 ≤ hi := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro q hq
    cases xs with
    | nil =>
      simpa [polyline] using hcorner q (by simpa [polyline] using hq)
    | cons b rest =>
      simp only [polyline,List.mem_cons,List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact hcorner q (by simp)
      · have ha := hcorner a (by simp)
        have hb := hcorner b (by simp)
        have hx := axisSegment_x_between a b q hs
        omega
      · exact ih (fun r hr => hcorner r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

theorem lowerPoints_x_bounds (first : Bool) (x : Int)
    (q : Pt) (hq : q ∈ lowerPoints first x) :
    x-1 ≤ q.1 ∧ q.1 ≤ x + (if first then 1 else 0) := by
  have hc : ∀ r ∈ lowerCorners first x,
      x-1 ≤ r.1 ∧ r.1 ≤ x + (if first then 1 else 0) := by
    cases first <;> simp [lowerCorners] <;> omega
  exact polyline_x_bounds (lowerCorners first x)
    (x-1) (x + (if first then 1 else 0)) hc q hq

theorem lowerPiece_x_bounds (p : Parity) (first : Bool) (x : Int)
    (a : PhysicalMove 3 Label) (ha : a ∈ lowerPiece p first x) :
    x-1 ≤ a.1 0 ∧ a.1 0 ≤ x + (if first then 1 else 0) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hq := lowerPoints_x_bounds first x (point (lowerPoints first x) i)
    (List.getElem_mem i.isLt)
  simpa [serialPiece,pos] using hq

theorem westPiece_x_bounds (p : Parity) (x : Int)
    (a : PhysicalMove 3 Label) (ha : a ∈ westRoutePiece p x) :
    x-31 ≤ a.1 0 ∧ a.1 0 ≤ x-2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hii : i.val < 30 := i.isLt
  simp [pos]
  omega

theorem segment_x_bounds (p : Parity) (first : Bool) (j : Nat)
    (a : PhysicalMove 3 Label) (ha : a ∈ segmentPiece p first j) :
    routeColumn j-32 ≤ a.1 0 ∧
      a.1 0 ≤ routeColumn j + (if first then 1 else 0) := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hmain | hfork
  · rcases List.mem_append.mp hmain with hlower | hwest
    · have h := lowerPiece_x_bounds p first (routeColumn j) a hlower
      omega
    · have h := westPiece_x_bounds p (routeColumn j) a hwest
      omega
  · simp only [List.mem_singleton] at hfork
    subst a
    cases first <;> simp [pos] <;> omega

end Tile.Construction.Passes.Fan.SegmentSeparation



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



end

-- source: Tile.Construction.Native.SeedFields
section

set_option autoImplicit false

namespace Tile.Construction.Native.SeedFields

open Tile.ATAM Tile.Geometry Tile.Simulation

/-- The semantic source-centre decoder names the same entry extracted by the
canonical singleton input. This is the naming premise of the emitted-seed
census, with no independent decoder-installation assumption. -/
theorem seed_names_input (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    (Tile.Construction.Native.StringDecodeTables.nativeDecodeTables code hcode hseed).seedOf
        (Tile.Construction.Seed.CodeBuilderSeedDecoder.seedCTile
            Tile.Construction.Seed.Inventory.runtimeLabel) =
      some (code.tileOfId (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
          hseed).entry.2) := by
  simp only [Tile.Construction.Native.StringDecodeTables.nativeDecodeTables]
  rw [Tile.Construction.Native.CommonSeedSourceDecoder.seedCTile_runtimeLabel_eq_sourceCentre,
    Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf_centre]
  have hs := (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).seed_eq
  congr 2
  simp [hs]

end Tile.Construction.Native.SeedFields



end

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Stem hit.** If no occurrence of `pat` can start inside `p` and `pat`
follows `p`, the replacement renders exactly `p ++ r` before an unknown
remainder. -/
theorem replace_hit (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ (pat ++ tail)).replace pat r = p ++ (r ++ tail') := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hfo : finish.offset = (p ++ pat).rawEndPos :=
        (Slice.Pos.splits_ofEqAppend he').offset_eq_rawEndPos
    rw [Slice.Pos.le_iff, hbo, hfo]
    simp [String.Pos.Raw.le_iff]
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat' s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmq
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmq
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨_, hhit⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  obtain ⟨rest, hr⟩ := hhit hm.matchesAt
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- Filling a `{0}`/`{1}` placeholder keeps the `c43-r1-BF0:` stem. -/
theorem cbp_fill_pre (x arg needle : String) (hn : needle = "{0}" ∨ needle = "{1}")
    (hx : Pre "c43-r1-BF0:" x) : Pre "c43-r1-BF0:" (x.replace needle arg) := by
  obtain ⟨tail, rfl⟩ := hx
  rcases hn with rfl | rfl
  · exact replace_keep _ tail _ arg (by decide) (by decide)
  · exact replace_keep _ tail _ arg (by decide) (by decide)

/-- Under the codebook certificate, every side-zero spelling the station
parser returns is in a CBP-native class. -/
theorem cbp_native_class (hcb : CBPCodebookNamespaced) (odd : Bool)
    (l : Tile.Construction.Select.Select.Label) (x : String)
    (h : nativeSpell? odd l = some x) : CBPNative x := by
  cases htpl : (if odd then oddTemplates else evenTemplates)[l.1]? with
  | none =>
    simp only [nativeSpell?, htpl] at h
    split at h
    · exact hcb.2 odd _ x h
    · contradiction
  | some t =>
    obtain ⟨arity, keyMode, template⟩ := t
    have ht := hcb.1 odd l.1 (arity, keyMode, template) htpl
    simp only [nativeSpell?, htpl] at h
    generalize (if keyMode then keyNames else stationNames) = names at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst x
      exact Or.inl ht
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at hx
      subst x
      exact Or.inl (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
      simp only [Option.pure_def, Option.some.injEq] at hy
      subst x
      exact Or.inl (cbp_fill_pre _ arg' "{1}" (Or.inr rfl)
        (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht))
    · contradiction

/-- Two replacements whose patterns cannot start inside a separating literal
keep it as the stem. -/
theorem lit_two_replace (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : Sep L) :
    Stem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

/-- The side rename keeps a separating stem on every CBP-native entry. -/
theorem cbp_sideSpell_stem (d : Fin 4) (x : String) (hx : CBPNative x) :
    Stem (sideSpell d x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
        "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
      ("FUP" ++ toString d.val) (by decide) (by decide)
    rw [h2]
    exact ⟨_, _, by decide, rfl⟩
  · obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString d.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString d.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    exact lit_two_replace _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

/-- The invalid-code fallback keeps its `~` stem under the side rename. -/
theorem cbp_invalid_stem (d : Fin 4) (n : Nat) :
    Stem (sideSpell d ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

/-- Station branch: under the codebook certificate, every source CBP station
spelling has a separating stem, for every side and every structured label. -/
theorem cbp_spell_stem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Construction.Select.Select.Label) :
    Stem (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_stem d l.2.1
  | some x => exact cbp_sideSpell_stem d x (cbp_native_class hcb l.1 l.2 x h)

end CBP

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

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

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Labels.LabelHead
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelHead

open Tile.ATAM Tile.Geometry

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

/-- **A label that is not the SEED centre bond.** -/
theorem NS.ne_seed {l : String} (h : NS l) : l ≠ "SEED:zm" := by
  obtain ⟨p, rest, ⟨hne, hS, -, -⟩, rfl⟩ := h
  intro he
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
  have hl := congrArg String.toList he
  rw [String.toList_append, hc] at hl
  have h1 : c = 'S' := by
    have := congrArg List.head? hl
    simpa using this
  apply hS
  rw [hc, h1]
  rfl

/-- The source SEED centre carries `SEED:zm` on `-z`. -/
theorem sourceCentre_zm :
    Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre Tile.Checker.TreeStock.zm =
        some "SEED:zm" := by
  unfold Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre
  rw [GlueLift.liftTile_apply]
  have h : Tile.Construction.Family.Seed.centre 15 Tile.Checker.TreeStock.zm =
      some ("SEED:" ++ "zm") := by
    unfold Tile.Construction.Family.Seed.centre Tile.Construction.Family.Seed.tile
    simp only [Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp]
    decide
  rw [h]
  decide

end Tile.Construction.Labels.LabelHead



end

-- source: Tile.Construction.Align.ApBox
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

namespace Tile.Construction.Align.ApBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Align.PaceJ

open Tile.Construction.Align.Chain

open Tile.Construction.Passes.Out.BtermLiftJ (P sh headCell cellsM bodyM routeM_eq routeM_fst)

open Tile.Construction.Chain.RetentionHome (place vec Lz hz)

open Tile.Construction.Model.Scale (Pt rot)

open Tile.ATAM.R5Service (Macro)

/-- The return cells at shift `sh (m+1)`: `x ∈ [-60, 29]`, `z ∈ [-60, 60]`. -/
theorem xz0 : ∀ c ∈ Tile.Construction.Return.RetSep.G0, -60 ≤ c.1 ∧ c.1 ≤ 29 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤
    60 := by decide

/-- The middle segment's cells. -/
theorem xz1 : ∀ c ∈ Tile.Construction.Return.RetSep.G1, -60 ≤ c.1 ∧ c.1 ≤ 29 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤
    60 := by decide

/-- The head path and LU. -/
theorem xz2 : ∀ c ∈ Tile.Construction.Return.RetSep.G2, -59 ≤ c.1 ∧ c.1 ≤ 29 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤
    60 := by decide

/-- **The return's `x`/`z` box**: every cell of the keyed return over `m + 1` stations (head
included) has `x ∈ [-60, 32 m + 60]` and `z ∈ [-60, 60]` in its leg frame. -/
theorem ret_xz (m : ℕ) : ∀ c ∈ cellsM m ++ [headCell m],
    -60 ≤ c.1 ∧ c.1 ≤ 32 * (m : ℤ) + 60 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤ 60 := by
  intro c hc
  rcases Tile.Construction.Return.RetSep.cell_cases m c hc with
      ⟨a, ha, rfl⟩ | ⟨k, hk1, hk2, a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have := xz0 a ha
    obtain ⟨a1, a2, a3⟩ := a
    simp only [sh, Prod.mk_add_mk] at this ⊢
    push_cast; omega
  · have := xz1 a ha
    have hk : (k : ℤ) ≤ m := by exact_mod_cast hk2
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    obtain ⟨a1, a2, a3⟩ := a
    simp only [sh, Prod.mk_add_mk] at this ⊢
    omega
  · have := xz2 a ha
    obtain ⟨a1, a2, a3⟩ := a
    simp only [sh, Prod.mk_add_mk] at this ⊢
    push_cast; omega

variable {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}
  {D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode} {b : Macro}

variable {V : Set (Position 3)} {side : Fin 4} {p₀ : Bool}

end Tile.Construction.Align.ApBox



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Passes.Cbp.Static45
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Static45

theorem cbp : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced

end Tile.Construction.Passes.Cbp.Static45



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

/-- The exact new constructor supplies only the proved emitted-seed fields. -/
theorem seed_fields :
    (representation code hcode hseed scalePred decoder).represented
        Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed scalePred decoder).seed = (code.system hcode).seed ∧
    (representation code hcode hseed scalePred decoder).AnchorDecoded
        Tile.Construction.Encoding.GridLayout.slice
        (codeData code hcode hseed scalePred decoder).anchor
        (simulator code hcode hseed scalePred decoder).seed ∧
    System.StatewiseHolds (simulator code hcode hseed scalePred decoder)
      (Tile.Blocks.DynamicalObligations.BlockNearRepresented
        (representation code hcode hseed scalePred decoder)
            Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed scalePred decoder))
      (simulator code hcode hseed scalePred decoder).seedState := by
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  let D := codeData code hcode hseed scalePred decoder
  have hcenter : ∀ i, ((D.center i : Fin D.scale) : Nat) =
      ((Tile.Construction.Model.Repr.centerOff D.n i : Fin _) : Nat) := by intro i; rfl
  have hprog : D.program.seed = Tile.Construction.Seed.MacroSeedProgram.r5SeedList D.n
      (input.entry.1.decode 2)
      (input.mask hcode) (input.words hcode)
      (r5Tid Tile.Construction.Platform.Platform.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel D.n (input.entry.1.decode 2)
        (input.mask hcode) (input.words hcode) Tile.Construction.Seed.MacroSeedProgram.centreRel)
      (r5Tid Tile.Construction.Platform.Platform.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel D.n (input.entry.1.decode 2)
        (input.mask hcode) (input.words hcode)) := by
    simp only [D, input, codeData, Tile.Construction.Seed.CodeBuilderSeed.codeDataOfSeed,
      Tile.Construction.Model.CodeBuilderTables.R5DecodeTables.toCodeData,
          Tile.Construction.Seed.CodeBuilderGeometry.ofCanonicalGeometry,
      Tile.Construction.Seed.CodeBuilderSeed.codeSeedProgram, r5ValidProgram,
          Tile.Construction.Seed.MacroSeedProgram.r5Program,
      Tile.Construction.Seed.CodeBuilderSeedInput.Input.origin]
  have hseedC : D.seedOf (Tile.Construction.Seed.CodeBuilderSeedDecoder.seedCTile
      Tile.Construction.Seed.Inventory.runtimeLabel) =
      some (code.tileOfId input.entry.2) :=
    Tile.Construction.Native.SeedFields.seed_names_input code hcode hseed
  exact Tile.Construction.Seed.CodeBuilderSeedFields.seedFields_of_emitted D input.seed_eq
      Tile.Construction.Seed.Inventory.runtimeLabel
    (input.mask hcode) (input.words hcode) (input.words_length hcode)
    (Tile.Construction.Seed.Seed.centre_stock (input.mask hcode)) hcenter hprog hseedC

theorem seed_blockNear :
    System.StatewiseHolds (simulator code hcode hseed scalePred decoder)
      (Tile.Blocks.DynamicalObligations.BlockNearRepresented
        (representation code hcode hseed scalePred decoder)
            Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed scalePred decoder))
      (simulator code hcode hseed scalePred decoder).seedState :=
  (seed_fields code hcode hseed scalePred decoder).2.2

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Intake.DispEnvTail
section

set_option autoImplicit false

set_option linter.unusedVariables false

namespace Tile.Construction.Intake.DispEnvTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Chain.RetentionHome (place vec Lz hz)

open Tile.Construction.Model.Scale (Pt rot)

open Tile.ATAM.R5Service (Macro)

open Tile.Construction.Passes.Fan.StructuralGuide (axisSegment polyline)

section Literal

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.PassTables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.SeamTables

/-- **FUP piece cells: `y ∈ [-1, 25]`, `z ∈ [-1, 18]`** (all passes, parities, kinds). -/
theorem fup_yz (j : Fin 9) (p : Bool) (a : PieceId) :
    ∀ e ∈ pieceOf j p a, -1 ≤ e.cell.2.1 ∧ e.cell.2.1 ≤ 25 ∧ -1 ≤ e.cell.2.2 ∧
      e.cell.2.2 ≤ 18 := by
  have hyz : ∀ {T : List Tile.Construction.Passes.Fup.PieceGenerated.Entry}
      {L : List Tile.Construction.Passes.Lift.Lift1J.Pt} {x0 x1 : ℤ},
      T.map Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell = L →
      (∀ q ∈ L, Tile.Geometry.Segments.InReg x0 x1 (-1) 25 (-1) 18 q) →
      ∀ e ∈ T, -1 ≤ e.cell.2.1 ∧ e.cell.2.1 ≤ 25 ∧ -1 ≤ e.cell.2.2 ∧ e.cell.2.2 ≤ 18 := by
    intro T L x0 x1 hT hL e he
    have h := slab_of_cells hT hL e he
    simp only [Tile.Geometry.Segments.InReg] at h
    omega
  cases a
  · exact hyz ((stationTable_cells j p false).trans (stationTable_cells0 p false))
      (Tile.Construction.Passes.Fup.Cells.station_slab _ false false)
  · exact hyz ((stationTable_cells j p true).trans (stationTable_cells0 p true))
      (Tile.Construction.Passes.Fup.Cells.station_slab _ true true)
  · exact hyz ((prefixTable_cells j p).trans (prefixTable_cells0 p))
      Tile.Construction.Passes.Fup.Cells.TR_slab
  · exact hyz ((segTable_cells j p false).trans (segTable_cells0 p false))
      (Tile.Construction.Passes.Fup.Cells.seg_slab false)
  · exact hyz ((segTable_cells j p true).trans (segTable_cells0 p true))
      (Tile.Construction.Passes.Fup.Cells.seg_slab true)
  · exact hyz ((headTable_cells j p).trans (headTable_cells0 p))
      Tile.Construction.Passes.Fup.Cells.HR_slab

section FanPos

open Tile.Checker.TreeStock (pos)

/-- The position of every element of a mapped list. -/
theorem map_fst_map {α β : Type} (l : List α) (f : α → Position 3 × β) :
    (l.map f).map Prod.fst = l.map (fun a => (f a).1) := by
  rw [List.map_map]
  rfl

/-- Positions of a `flatMap` whose blocks' positions depend only on the position. -/
theorem map_fst_flatMap {α β : Type} (g : Position 3 × α → List (Position 3 × β))
    (h : Position 3 → List (Position 3)) (hg : ∀ x, (g x).map Prod.fst = h x.1) :
    ∀ l : List (Position 3 × α), (l.flatMap g).map Prod.fst = (l.map Prod.fst).flatMap h
  | [] => rfl
  | x :: l => by
      simp only [List.flatMap_cons, List.map_append, List.map_cons, hg x,
        map_fst_flatMap g h hg l]

/-- Positions of a `flatMap` over any list. -/
theorem map_flatMap_any {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_append, map_flatMap_any f g l]

theorem all_map_any {α β : Type} (f : α → β) (q : β → Bool) :
    ∀ l : List α, (l.map f).all q = l.all (fun a => q (f a))
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.all_cons, all_map_any f q l]

theorem reader_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralReader.readerPiece p s b).map Prod.fst =
        readerPosL b := by
  unfold Tile.Construction.Passes.Fan.StructuralReader.readerPiece readerPosL
  rw [map_fst_map]

theorem rawStore_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece p s b).map Prod.fst =
      rawStorePos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece rawStorePos
  cases p
  · simp only [List.map_append, map_fst_map]
    rfl
  · simp only [List.map_append, map_fst_map]
    rfl

theorem nativeStore_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.nativeStorePiece p s b).map Prod.fst =
      nativeStorePos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.nativeStorePiece nativeStorePos
  dsimp only
  rw [map_fst_flatMap _ _ ?_, rawStore_fst]
  rintro ⟨q, t⟩
  dsimp only
  split_ifs <;> rfl

theorem excursion_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece p s b).map Prod.fst =
      excursionPos (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece excursionPos
  rw [map_fst_map]

theorem nativeReturn_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.nativeReturnPiece p s b).map Prod.fst =
      nativeReturnPos p (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.nativeReturnPiece
      Tile.Construction.Passes.Fan.Station.nativeReturnPath
    nativeReturnPos
  dsimp only
  rw [List.map_append, map_flatMap_any]
  congr 1
  · congr 1
    funext i
    -- `split_ifs` also splits the bridge's `if p then 5 else 3` on the right only (the left
    -- keeps it inside `returnBridge`), so fix `p` and close the inconsistent branches.
    split_ifs <;> cases p <;> first | rfl | contradiction | simp_all
  · cases p <;> rfl

theorem guide_fst (p : Bool) (next : Tile.Construction.Passes.Fan.Core.State) :
    (Tile.Construction.Passes.Fan.StructuralGuide.guidePiece p next).map Prod.fst = guidePos := by
  unfold Tile.Construction.Passes.Fan.StructuralGuide.guidePiece guidePos
  rw [map_fst_map]

/-- **The station template's positions are `stationPos`**, for every control state. -/
theorem station_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.stationPiece p s b).map Prod.fst =
      stationPos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.stationPiece
      Tile.Construction.Passes.Fan.Station.nativeStationPiece stationPos
  simp only [List.map_append, reader_fst, nativeStore_fst, excursion_fst, nativeReturn_fst,
    guide_fst, List.map_cons, List.map_nil]
  all_goals rfl

theorem ofPos_pos (a b c : ℤ) : ofPos (pos a b c) = (a, b, c) := rfl

theorem rawStorePos_eq (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    rawStorePos p b o = startP p b ++ runP p b o.1 ++ termP p o.1 := by
  cases p <;> rfl

theorem cover_rawStore (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((rawStorePos p b o).map ofPos) (rawStoreB p b o.1) := by
  rw [rawStorePos_eq, List.map_append, List.map_append]
  refine ((Shear.covers_points _).append ?_).append (Shear.covers_points _)
  unfold runP
  simp only [List.map_map, Function.comp_def, ofPos_pos]
  exact Shear.covers_upF (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
      (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b + 1) 2
    (Tile.Construction.Passes.Fan.StructuralStore.northRunCount b o.1)

theorem nativeStore_cells (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (nativeStorePos p b o).map ofPos =
      (rawStorePos p b o).flatMap fun q =>
        preS p o.1 q ++ Shear.nsP (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
            (ofPos q) :: [] := by
  unfold nativeStorePos
  try dsimp only
  rw [map_flatMap_any]
  congr 1
  funext q
  try dsimp only
  unfold preS
  split_ifs <;> first | rfl | contradiction

theorem cover_store (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((nativeStorePos p b o).map ofPos)
      ((rawStoreB p b o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          o.1)) ++
        [((Tile.Construction.Passes.Fan.StructuralStore.storeX p,
            Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2),
          (Tile.Construction.Passes.Fan.StructuralStore.storeX p,
              Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2))]) := by
  rw [nativeStore_cells]
  refine Shear.covers_ins (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1) ofPos
      (preS p o.1) (fun _ => [])
    _ (cover_rawStore p b o) ?_
  intro q _ d hd
  simp only [List.append_nil, preS] at hd
  split_ifs at hd
  · rw [List.mem_singleton] at hd
    rw [hd]
    exact ⟨_, List.mem_singleton_self _, Segments.inBox_self _⟩
  · simp at hd

/-- The excursion lies in the segment boxes of its corners. -/
theorem cover_excursion (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((excursionPos o).map ofPos)
      (Segments.pieceBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners
          o)) := by
  intro q hq
  unfold excursionPos at hq
  rw [List.map_map, List.mem_map] at hq
  obtain ⟨i, -, rfl⟩ := hq
  have h :
      Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint o i ∈
          Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints o := by
    unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint
    exact List.getElem_mem ..
  obtain ⟨bx, hbx, hin⟩ :=
    Tile.Construction.Passes.Lift.PolylineShear.covers_polyline
        (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners o) _ h
  exact ⟨bx, hbx, hin⟩

theorem guidePoints_eq : Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
    polyline guideCorners := rfl

/-- The guide lies in the segment boxes of its corners. -/
theorem cover_guide : Segments.Covers (guidePos.map ofPos) (Segments.pieceBoxes guideCorners) := by
  intro q hq
  unfold guidePos at hq
  rw [List.map_map, List.mem_map] at hq
  obtain ⟨i, -, rfl⟩ := hq
  have h : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i ∈
      Tile.Construction.Passes.Fan.StructuralGuide.guidePoints := by
    unfold Tile.Construction.Passes.Fan.StructuralGuide.thisPoint
        Tile.Construction.Passes.Fan.StructuralGuide.sourcePoint
    exact List.getElem_mem ..
  rw [guidePoints_eq] at h
  obtain ⟨bx, hbx, hin⟩ := Tile.Construction.Passes.Lift.PolylineShear.covers_polyline guideCorners
      _ h
  exact ⟨bx, hbx, hin⟩

/-- The even return points, by pieces. -/
theorem even_pieces (w : Bool) :
    Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints w =
      ((if w then [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0), (3, 17, 0),
          (3, 18, 0)]
        else [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      (List.range 17).map (fun k : ℕ => ((3 : ℤ), (17 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)] := by
  unfold Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints
  rfl

/-- The odd return points, by pieces. -/
theorem odd_pieces (w : Bool) :
    Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints w =
      ([(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
          (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 1),
            (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3)] ++
        (List.range (19 - Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w + 1 +
                          (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      (List.range 18).map (fun k : ℕ => ((5 : ℤ), (18 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)] := by
  unfold Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints
  simp only [Shear.map_bind_cast]

theorem cover_return (p w : Bool) :
    Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w)
        (rawReturnB p w) := by
  cases p
  · change Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints w) _
    rw [even_pieces]
    exact ((Shear.covers_points _).append (Shear.covers_down 3 17 3 17)).append
      (Shear.covers_points _)
  · change Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints w) _
    rw [odd_pieces]
    exact ((Shear.covers_points _).append (Shear.covers_down 5 18 3 18)).append
      (Shear.covers_points _)

theorem finRange_returnPoint (p w : Bool) :
    (List.finRange (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w).length).map
      (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p w) =
          Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w := by
  first
    | exact List.finRange_map_get (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w)
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp [Tile.Construction.Passes.Fan.StructuralReturn.returnPoint])

theorem nativeReturn_cells (p : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (nativeReturnPos p o).map ofPos =
      (List.finRange (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p
          o.1).length).flatMap (fun i =>
        ([] : List (ℤ × ℤ × ℤ)) ++
          Shear.nsP (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
            (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p o.1 i) :: postR p o.1 i) ++
                loC p := by
  unfold nativeReturnPos
  dsimp only
  rw [List.map_append, map_flatMap_any]
  congr 1
  · congr 1
    funext i
    try dsimp only
    unfold postR
    cases Tile.Construction.Passes.Fan.Station.crossesDown p o.1 i <;> rfl
  · cases p <;> rfl

theorem cover_nativeReturn (p : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((nativeReturnPos p o).map ofPos)
      (((rawReturnB p o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          o.1)) ++
        [((if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 3),
          (if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1,
              3))]) ++ pts (loC p)) := by
  rw [nativeReturn_cells]
  refine Segments.Covers.append ?_ (Shear.covers_points _)
  refine Shear.covers_ins (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
    (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p o.1) (fun _ => []) (postR p o.1) _
        ?_ ?_
  · rw [finRange_returnPoint]
    exact cover_return p o.1
  · intro i _ d hd
    simp only [List.nil_append, postR] at hd
    -- case on the crossing only: `split_ifs` would also split the bridge column `if p`
    by_cases hc : Tile.Construction.Passes.Fan.Station.crossesDown p o.1 i = true
    · rw [if_pos hc, List.mem_singleton] at hd
      rw [hd]
      exact ⟨_, List.mem_singleton_self _, Segments.inBox_self _⟩
    · rw [if_neg hc] at hd
      simp at hd

/-- **The station cells lie in the station boxes.** -/
theorem cover_station (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((stationPos p b o).map ofPos) (stBoxes p b o) := by
  unfold stationPos stBoxes
  simp only [List.map_append]
  exact (((((Shear.covers_points _).append (cover_store p b o)).append (cover_excursion o)).append
    (cover_nativeReturn p o)).append cover_guide).append (Shear.covers_points _)

theorem posOK_of_box {bx : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} {x : Position 3} (h : fanBox bx = true)
    (hc : Segments.InBox bx.1 bx.2 (ofPos x)) : posOK x = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := of_decide_eq_true h
  unfold Segments.InBox at hc
  simp only [ofPos] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  unfold posOK
  refine decide_eq_true ⟨⟨by omega, by omega, by omega, by omega⟩, fun hx hz => ?_⟩
  rcases h5 (by omega) (by omega) (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; omega
  · right; omega

/-- Every box of a concatenation. -/
theorem ball_append {L M : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))}
    (hL : ∀ bx ∈ L, fanBox bx = true) (hM : ∀ bx ∈ M, fanBox bx = true) :
    ∀ bx ∈ L ++ M, fanBox bx = true :=
  fun bx hbx => (List.mem_append.mp hbx).elim (hL bx) (hM bx)

theorem reader_boxes (b : Bool) : ∀ bx ∈ pts ((readerPosL b).map ofPos), fanBox bx = true := by
  cases b <;> decide +kernel

theorem store_boxes (p b w : Bool) :
    ∀ bx ∈
        (rawStoreB p b w).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        w)) ++
      [((Tile.Construction.Passes.Fan.StructuralStore.storeX p,
          Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2),
        (Tile.Construction.Passes.Fan.StructuralStore.storeX p,
            Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2))],
      fanBox bx = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem excursion_boxes (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ∀ bx ∈ Segments.pieceBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners
        o), fanBox bx = true := by
  obtain ⟨a, c, d⟩ := o
  cases a <;> cases c <;> cases d <;> decide +kernel

theorem return_boxes (p w : Bool) :
    ∀ bx ∈
        ((rawReturnB p w).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        w)) ++
      [((if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3),
        (if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3))]) ++
            pts (loC p),
      fanBox bx = true := by
  cases p <;> cases w <;> decide +kernel

theorem guide_boxes : ∀ bx ∈ Segments.pieceBoxes guideCorners, fanBox bx = true := by
  decide +kernel

theorem fork_boxes : ∀ bx ∈ pts ([pos 31 1 0].map ofPos), fanBox bx = true := by
  decide +kernel

theorem stBoxes_ok (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ∀ bx ∈ stBoxes p b o, fanBox bx = true := by
  unfold stBoxes
  exact ball_append (ball_append (ball_append (ball_append (ball_append (reader_boxes b)
    (store_boxes p b o.1)) (excursion_boxes o)) (return_boxes p o.1)) guide_boxes) fork_boxes

/-- **Every FAN station shape satisfies the station check**, for every parity, read bit and
output, read off the boxes. -/
theorem stationPos_ok (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (stationPos p b o).all posOK = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨bx, hbx, hin⟩ := cover_station p b o (ofPos x) (List.mem_map_of_mem hx)
  exact posOK_of_box (stBoxes_ok p b o bx hbx) hin

theorem stationOK_all : ∀ (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool),
    stationOK p s b = true := by
  intro p s b
  have h : (stationPos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b)).all posOK =
      true :=
    stationPos_ok p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b)
  rw [← station_fst, all_map_any] at h
  exact h

end FanPos

open Tile.Construction.Passes.Fan.Driver in
/-- **FAN station templates**: `y ∈ [-1, 22]`, `z ∈ [-44, 7]`, and the station fact on the low
`x` face: `x = -1 ∧ z ≤ 0 → y ∈ {-1, 3}`. -/
theorem station_box (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    ∀ q ∈ (fanDriver p).template s b,
      (-1 ≤ q.1 1 ∧ q.1 1 ≤ 22 ∧ -44 ≤ q.1 2 ∧ q.1 2 ≤ 7) ∧
        (q.1 0 = -1 → q.1 2 ≤ 0 → q.1 1 = -1 ∨ q.1 1 = 3) := by
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp (stationOK_all p s b) q hq)

/-- **The head**: `x ∈ [-3, 1]`, `y ∈ [8, 25]`, `z ∈ [-43, 11]`, and no head cell is a gate. -/
theorem head_box : ∀ j, j < (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length →
    (-3 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 0 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 0 ≤ 1 ∧
      8 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 1 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 1 ≤ 25 ∧
      -43 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 2 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 2 ≤ 11) ∧
    ∀ k : Fin 3, Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j ≠
      Tile.Checker.TreeStock.pos (-1) 18 (-(21 * (k.val : ℤ))) := by
  decide +kernel

end Literal

/-- Axis interpolation keeps the third coordinate between its endpoints. -/
theorem axisSegment_z_between (a b q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hq : q ∈ axisSegment a b) : min a.2.2 b.2.2 ≤ q.2.2 ∧ q.2.2 ≤ max a.2.2 b.2.2 := by
  by_cases hx0 : b.1 - a.1 = 0
  · by_cases hy0 : b.2.1 - a.2.1 = 0
    · by_cases hp : 0 < b.2.2 - a.2.2
      · have hlt : a.2.2 < b.2.2 := by omega
        have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
            (a.1, a.2.1, a.2.2 + ((i + 1 : Nat) : Int))) := by
          simpa [axisSegment, hx0, hy0, hp, hlt] using hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
        have hn : i < (b.2.2 - a.2.2).natAbs := List.mem_range.mp hi
        have hn' : (i : Int) < ((b.2.2 - a.2.2).natAbs : Int) := by omega
        rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
        simp only
        omega
      · have hz0 : b.2.2 - a.2.2 ≤ 0 := by omega
        have hnlt : ¬ a.2.2 < b.2.2 := by omega
        have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun (i : Nat) =>
            (a.1, a.2.1, a.2.2 + (-1 + -(i : Int)))) := by
          simpa [axisSegment, hx0, hy0, hp, hnlt] using hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
        have hn := List.mem_range.mp hi
        have hn' : (i : Int) < ((b.2.2 - a.2.2).natAbs : Int) := by omega
        rw [show b.2.2 - a.2.2 = -(a.2.2 - b.2.2) by ring, Int.natAbs_neg,
          Int.natAbs_of_nonneg (by omega)] at hn'
        simp only
        omega
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1 - a.1 then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
      simpa [axisSegment, hx0] using hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
    exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- **A polyline stays in every `y`/`z` box containing its corners.** -/
theorem polyline_yz_bounds (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (ylo yhi zlo zhi : Int) :
    (∀ q ∈ xs, ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi) →
    ∀ q ∈ polyline xs, ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro h q hq
    cases xs with
    | nil =>
      simp only [polyline, List.mem_singleton] at hq
      subst q
      exact h a (by simp)
    | cons b rest =>
      simp only [polyline, List.mem_cons, List.mem_append, or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · have ha := h a (by simp)
        have hb := h b (by simp)
        have hy := Tile.Construction.Passes.Delay.StageGeometry.axisSegment_y_between a b q hs
        have hz := axisSegment_z_between a b q hs
        have hyl := le_min ha.1 hb.1
        have hyu := max_le ha.2.1 hb.2.1
        have hzl := le_min ha.2.2.1 hb.2.2.1
        have hzu := max_le ha.2.2.2 hb.2.2.2
        omega
      · exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

section Bases

end Bases

end Tile.Construction.Intake.DispEnvTail



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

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

-- source: Tile.Construction.Transport.WitnessTransport
section

set_option autoImplicit false

namespace Tile.Construction.Transport.WitnessTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {block : Position 2} {target : TileType 2 (GluePort code.Label)}

/-- **ReprDecode.** A witness in a state is the exact represented value of its block. -/
theorem _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.represented_eq
    {st : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        block = some target := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  exact w.decode

end

end Tile.Construction.Transport.WitnessTransport



end

-- source: Tile.Construction.Select.Input
section

set_option autoImplicit false

namespace Tile.Construction.Select.Input

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ReceiverInput

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem parent_rank_lt (child parent : history.NonseedOccurrence)
    (href : (raw.parent child).atom.ref = .birth (history.rank parent)) :
    history.rank parent < history.rank child := by
  have h := (raw.parent child).atom.earlier
  rw [href] at h
  exact h

theorem fromReceiver_transfer (ancestry : AuthenticatedAncestry raw)
    {parent child : history.NonseedOccurrence}
    {word word' : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side side' : Fin 4}
        {odd odd' : Bool}
    {frame frame' : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame}
    (hlt : history.rank parent < history.rank child)
    (h : FromReceiver (hcode := hcode) (hseed := hseed) ancestry parent word side odd frame)
    (hw : word = word') (hs : side = side') (ho : odd = odd') (hf : frame = frame') :
    FromReceiver (hcode := hcode) (hseed := hseed) ancestry child word' side' odd' frame' := by
  subst hw hs ho hf
  obtain ⟨src, context, index, hr, rest⟩ := h
  exact ⟨src, context, index, lt_trans hr hlt, rest⟩

/-- Every local SELECT station edge keeps the input word, side, parity and frame. -/
theorem stationEdge_keeps {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame := by
  cases edge with
  | serial word side odd frame => exact ⟨word, side, odd, frame⟩
  | pending refinement => exact ⟨refinement.1, refinement.2.1, refinement.2.2.1,
      refinement.2.2.2.1⟩
  | nextColumn word side odd frame => exact ⟨word, side, odd, frame⟩

/-- **Every registered SELECT station reads its receiver's normalized word.** -/
theorem select_station_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      FromReceiver (hcode := hcode) (hseed := hseed) ancestry child
        role.word role.side role.odd role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, hlt, hps, word, side, parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf⟩ := stationEdge_keeps edge
        exact fromReceiver_transfer ancestry hlt (ih _ hlt parent rfl before oldChoice hps)
          hw hs ho hf

/-- **Every registered SELECT return reads its receiver's normalized word.** -/
theorem select_return_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectReturn role choice →
      FromReceiver (hcode := hcode) (hseed := hseed) ancestry child
        role.word role.side role.odd role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | selectReset before _ _ edge =>
        obtain ⟨hw, hs, ho, hf, -⟩ := edge
        exact fromReceiver_transfer ancestry hlt
          (select_station_input ancestry parent before (some choice) hps) hw hs ho hf
    | selectReturn before _ _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := edge
        exact fromReceiver_transfer ancestry hlt (ih _ hlt parent rfl before choice hps)
          hw hs ho hf

end

end Tile.Construction.Select.Input



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

/-- **Every registered SELECT station has a receiver C′/D′ ancestor** whose SELECT data it
carries. -/
theorem select_station_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        Anc raw src child ∧ (ancestry.registration src).source = .receiver context (.cd index) ∧
        role.word = context.selectWord ∧ role.side = context.selectSide ∧ role.odd = false ∧
        role.frame = context.selectFrame hcode hseed := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, Relation.ReflTransGen.single hpc, hps, word, side,
          parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := stationEdge_facts edge
        obtain ⟨src, context, index, hanc, hreg, hw', hs', ho', hf'⟩ :=
          ih _ hlt parent rfl before oldChoice hps
        exact ⟨src, context, index, hanc.tail hpc, hreg, hw.symm.trans hw', hs.symm.trans hs',
          ho.symm.trans ho', hf.symm.trans hf'⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Invariant.RootOwnership
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.RootOwnership

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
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

/-- A bounded signed cell placed in block `q` has exactly its signed
coordinates as centred coordinates. -/
theorem centred_cellOf_blockOff (n : ℕ) (q w : Position 3)
    (hw : Tile.Construction.Select.Sites.Bounded n w) :
    Tile.Construction.Model.ServiceModel.centred n q (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale n) q (Tile.Construction.Model.Repr.blockOff n w)) =
      (w 0, w 1, w 2) := by
  simp only [Tile.Construction.Model.ServiceModel.centred, Blocks.cellOf]
  rw [Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 0,
      Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 1,
    Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 2]
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The decoder centre cell is at depth `halfScale ≥ 170` from every face. -/
theorem centre_deepIn (n : ℕ) (q : Position 3) :
    DeepIn n q (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
        (Tile.Construction.Model.Repr.centerOff n)) := by
  have hH := Tile.Construction.Chain.RetentionCommit.half_ge n
  have hb : Tile.Construction.Select.Sites.Bounded n
      (Tile.Construction.Race.Generated.pos 0 0 (-14)) := by
    intro i
    fin_cases i <;> simp [Tile.Construction.Race.Generated.pos] <;> omega
  intro f
  rw [centerOff_eq, centred_cellOf_blockOff n q _ hb]
  fin_cases f <;> simp [Tile.Construction.Native.RetentionNotch.depthOf,
                      Tile.Construction.Race.Generated.pos] <;> omega

/-- Every in-range SELECT station cell is at depth at least 130. -/
theorem station_deepIn (n : ℕ) (q : Position 3) (d : Fin 4) (k : ℕ)
    (hk : k < Tile.Construction.Select.Sites.siteCount n) :
    DeepIn n q (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
        (Tile.Construction.Select.Sites.station n d k)) := by
  intro f
  rw [Tile.Construction.Take.Last.station_centred n q d k hk]
  obtain ⟨h1,h2,h3,h4⟩ := Tile.Construction.Take.Last.station_deep n d k hk
  fin_cases f <;> simp only [Tile.Construction.Native.RetentionNotch.depthOf] <;> omega

section Layout

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

theorem layout_station :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station =
      Tile.Construction.Select.Sites.station code.tiles.length := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

theorem layout_entryCount (side : Fin 4) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entryCount side =
      Tile.Construction.Select.Sites.siteCount code.tiles.length := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

end Layout

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every cell of every exact prime witness (seed or Commit) is deep in its
own block: the centre, and the TAKE/PASS stations `0..index` with
`index < siteCount`. M3 §4.2, line 116. -/
theorem witness_cell_deepIn {source : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (witness : ExactDecoderWitness code hcode hseed source block targetTile)
    {cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)}
        (hcell : cell ∈ witness.cells) :
    DeepIn code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed block)
      (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell) := by
  cases witness with
  | seed centerTile present seed_eq =>
    simp only [ExactDecoderWitness.cells, Finset.mem_singleton] at hcell
    subst hcell
    rw [layout_center]
    exact centre_deepIn _ _
  | commit centerTile present nonseed side index side_eq bound takeTile take_present take_class
      passTiles pass_present pass_class entry_eq =>
    simp only [ExactDecoderWitness.cells, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range] at hcell
    rcases hcell with rfl | ⟨j,hj,rfl⟩
    · rw [layout_center]
      exact centre_deepIn _ _
    · rw [layout_entryCount] at bound
      rw [layout_station]
      exact station_deepIn _ _ side j (by omega)

/-- No noninitial occurrence is placed on an initially occupied cell. -/
theorem placement_seed_vacant {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source) (o : history.NonseedOccurrence) :
    (simulator code hcode hseed).seed (history.placement o).position = none := by
  cases history with
  | finite placements run =>
    change Fin placements.length at o
    change (simulator code hcode hseed).seed (placements.get o).position = none
    rcases hvalue : (simulator code hcode hseed).seed (placements.get o).position with _ | t
    · rfl
    · have hstart : (simulator code hcode hseed).seedState.1 (placements.get o).position =
        some t := by
        rw [seedState_raw]; exact hvalue
      exact absurd rfl (run.position_ne_of_start_value _ hstart (List.get_mem placements o))
  | omega src trace finish_eq =>
    change Nat at o
    have hmem : trace.placement o ∈ trace.prefixPlacements (o+1) := by
      unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
      exact List.mem_ofFn.mpr ⟨⟨o,Nat.lt_succ_self o⟩,rfl⟩
    change (simulator code hcode hseed).seed (trace.placement o).position = none
    rcases hvalue : (simulator code hcode hseed).seed (trace.placement o).position with _ | t
    · rfl
    · have hstart : (simulator code hcode hseed).seedState.1 (trace.placement o).position =
        some t := by
        rw [seedState_raw]; exact hvalue
      exact absurd rfl ((trace.prefixRun (o+1)).position_ne_of_start_value _ hstart hmem)

/-- Every tile of the final state of an actual history is an initial seed
tile or the tile of one of its noninitial occurrences, at that cell. -/
theorem final_seed_or_occurrence {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source)
    {p : Position 3} {t : TileType 3 (GluePort String)} (h : source.1 p = some t) :
    (simulator code hcode hseed).seed p = some t ∨
      ∃ o : history.NonseedOccurrence,
        (history.placement o).position = p ∧ (history.placement o).tile = t := by
  cases history with
  | finite placements run =>
    rcases run.start_value_or_exists_placement _ h with hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      right
      refine ⟨i,?_,?_⟩
      · change (placements.get i).position = p
        rw [hi]; exact hpos
      · change (placements.get i).tile = t
        rw [hi]; exact htile
  | omega src trace finish_eq =>
    rw [← finish_eq,System.OmegaSequence.limitState_val] at h
    obtain ⟨stage,hstage⟩ := (src.limitRaw_eq_some_iff (simulator code hcode hseed) p t).mp h
    rcases (trace.prefixRun stage).start_value_or_exists_placement _ hstage with
      hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements at hmem
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
      right
      refine ⟨(i.val : Nat),?_,?_⟩
      · change (trace.placement i.val).position = p
        rw [hi]; exact hpos
      · change (trace.placement i.val).tile = t
        rw [hi]; exact htile

/-- The slice embedding is injective (it has a left inverse). -/
theorem embed_injective : Function.Injective (Tile.Construction.Encoding.GridLayout.slice.embed) :=
  Tile.Construction.Encoding.GridLayout.slice.project_embed.injective

/-- `NativeSeed` for EVERY exact witness, from no-fresh-seed-centre. -/
theorem nativeSeed_of_fresh (fresh : NoFreshSeedCentre code hcode hseed)
    {source : (simulator code hcode hseed).State} (history : SourceHistory code hcode hseed source)
    {block : Position 2} {targetTile : TileType 2 (GluePort code.Label)}
    (witness : ExactDecoderWitness code hcode hseed source block targetTile) :
    witness.NativeSeed := by
  cases witness with
  | seed centerTile present seed_eq =>
    simp only [ExactDecoderWitness.NativeSeed]
    simp only [Blocks.extract_apply] at present
    rcases final_seed_or_occurrence history present with hseedCell | ⟨o,hpos,htile⟩
    · exact hseedCell
    · have := fresh source history o block hpos
      rw [htile, seed_eq] at this
      exact absurd this (Option.some_ne_none _)
  | commit => trivial

/-- M3 §1 clause 5 for EVERY actual history and authenticated ancestry. -/
theorem decoderRootOwnership_of (envelope : RegistrationEnvelope code hcode hseed)
    (fresh : NoFreshSeedCentre code hcode hseed)
    {source : (simulator code hcode hseed).State} (history : SourceHistory code hcode hseed source)
    (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw)
    (materials : SourceMaterial.AuthenticatedMaterials ancestry) :
    DecoderRootOwnership history ancestry.registration := by
  intro block targetTile witness
  have native := nativeSeed_of_fresh fresh history witness
  refine ⟨native,?_⟩
  rintro child ⟨cell,hcell,hpos⟩
  have hdeep := witness_cell_deepIn witness hcell
  cases witness with
  | seed centerTile present seed_eq =>
    exfalso
    simp only [ExactDecoderWitness.cells, Finset.mem_singleton] at hcell
    subst hcell
    simp only [ExactDecoderWitness.NativeSeed] at native
    have hvacant := placement_seed_vacant history child
    rw [hpos,native] at hvacant
    exact Option.some_ne_none _ hvacant
  | commit =>
    rcases envelope source history raw ancestry materials child with hin | ⟨-,f,hblk,hdepth⟩
    · rw [hpos,Blocks.blockIndex_cellOf] at hin
      exact (embed_injective hin).symm
    · rw [hpos,Blocks.blockIndex_cellOf] at hdepth
      have := hdeep f
      omega

/-- M2 at every finite stage, from the first-opening sponsor: already occupied
blocks keep their sponsor by representation monotonicity (DISTANCE-ONE §1). -/
theorem finite_mapsCleanly_of_sponsor (sponsor : FirstOpeningSponsor code hcode hseed)
    {source : (simulator code hcode hseed).State}
    (hfinite : (simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState
        source) :
    (representation code hcode hseed).MapsCleanly Tile.Construction.Encoding.GridLayout.slice
        source.1 := by
  refine Tile.Construction.Model.Witness.mapsCleanly_of_finiteStep (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice
    (simulator code hcode hseed) (Tile.Construction.Platform.Construction.seed_blockNear code hcode
        hseed 0 []) ?_
    (Or.inl hfinite)
  intro before hbefore p tile hattach hstate
  unfold Tile.Blocks.DynamicalObligations.BlockNearRepresented
  intro P hP
  have hsub : Configuration.IsSubconfiguration before.1
      ((simulator code hcode hseed).attachState before p tile hattach).1 := by
    rw [(simulator code hcode hseed).attachState_val before p tile hattach]
    exact Configuration.isSubconfiguration_place hattach.2.1
  have hmono := fun {Q : Position 3} (h : Blocks.NearRepresented
      Tile.Construction.Encoding.GridLayout.slice
      ((representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          before.1) Q) =>
    Tile.Blocks.DynamicalObligations.nearRepresented_mono
        Tile.Construction.Encoding.GridLayout.slice
      ((representation code hcode hseed).represented_mono
          Tile.Construction.Encoding.GridLayout.slice hsub) h
  have hPeq : P = Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p :=
    ((Blocks.mem_cells_iff _ _ _).mp hP).symm
  subst hPeq
  by_cases hocc : ∃ q ∈ Blocks.cells (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p), ∃ t,
          before.1 q = some t
  · obtain ⟨q,hq,t,ht⟩ := hocc
    exact hmono (hstate q t ht _ hq)
  · apply hmono
    refine sponsor before hbefore hstate p tile hattach ?_
    intro q hq
    rcases hvalue : before.1 q with _ | t
    · rfl
    · exact (hocc ⟨q,hq,t,hvalue⟩).elim

/-- The field's endpoint for one installed code, from the three residuals. -/
theorem cleanAndRootOwnership_of (envelope : RegistrationEnvelope code hcode hseed)
    (fresh : NoFreshSeedCentre code hcode hseed) (sponsor : FirstOpeningSponsor code hcode hseed) :
    CleanAndRootOwnership code hcode hseed := by
  intro source history raw ancestry materials
  exact ⟨decoderRootOwnership_of envelope fresh history raw ancestry materials,
    fun hfinite => finite_mapsCleanly_of_sponsor sponsor hfinite⟩

/-- The exact type of `I2Open.finite_clean_and_root_ownership`, from the
three residual theorems. This is a reduction, not a discharge. -/
theorem finite_clean_and_root_ownership_of (h : CleanRootObligations) :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed := by
  intro certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth
  obtain ⟨envelope,fresh,sponsor⟩ :=
    h certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth
  exact cleanAndRootOwnership_of envelope fresh sponsor

end

end Tile.Construction.Invariant.RootOwnership



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Passes.Cbp.TakeExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakeExclusion

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead

theorem NSTile.ne_sourceCentre {t : TileType 3 (GluePort String)} (h : NSTile t) :
    t ≠ Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre := by
  intro he
  have hz : t Tile.Checker.TreeStock.zm = some "SEED:zm" := by
    rw [he]; exact sourceCentre_zm
  exact (h _ _ hz).ne_seed rfl

theorem nsTile_cbp (side : Fin 4) (odd : Bool) (t : PTile) :
    NSTile (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
          t)) := by
  intro e l hl
  rw [Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply, Option.map_map] at hl
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (Tile.Construction.Seed.RootedNative.cbp_spell_stem
      Tile.Construction.Passes.Cbp.Static45.cbp side (odd, a)).append _

end Tile.Construction.Passes.Cbp.TakeExclusion



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

/-- A quarter turn keeps a symmetric horizontal bound and the z coordinate. -/
theorem rotate_bounds (r : QuarterTurn) (p : Position 3) (B : ℤ)
    (h0 : -B ≤ p 0 ∧ p 0 ≤ B) (h1 : -B ≤ p 1 ∧ p 1 ≤ B) :
    (-B ≤ r.rotatePosition p 0 ∧ r.rotatePosition p 0 ≤ B) ∧
      (-B ≤ r.rotatePosition p 1 ∧ r.rotatePosition p 1 ≤ B) ∧
        r.rotatePosition p 2 = p 2 := by
  cases r <;> simp [QuarterTurn.rotatePosition] <;> omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Select.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Select.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube (receiverC_eq receiverM_eq receiverHeight_eq context_centre rotate_bounds translate_centre_eq_at)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A displacement within the cube half-width keeps the centre's block. -/
theorem blockIndex_translate_centre_wide (n : ℕ) (q v : Position 3)
    (h0 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 0 ∧ v 0 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h1 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 1 ∧ v 1 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h2 : -100 ≤ v 2 ∧ v 2 ≤ 100) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Position.translate v (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
            (Tile.Construction.Model.Repr.centerOff n))) =
      q := by
  rw [translate_centre_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  obtain ⟨hH, -, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  rw [hH]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega

/-- **A SELECT-frame point of the SELECT/dispatch local box is in the receiver cube.** -/
theorem select_point_cube (context : ReceiverContext code) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -100 ≤ u 1 ∧ u 1 ≤ 34 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) +
        180)
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((context.selectFrame hcode hseed).place u) =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  set w : Position 3 :=
    Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
        receiverM code.tiles.length) + 0 -
      Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
          (receiverHeight code.tiles.length) +
        u with hw
  have heq : (context.selectFrame hcode hseed).place u =
      Position.translate (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w)
        (context.centre hcode hseed) := by
    rw [selectFrame_place, hw]
    simp only [Position.translate, map_add, map_sub]
    abel
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have hA := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).1
  have e0 : w 0 = -(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 +
      u 0 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e1 : w 1 = -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 +
      u 1 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e2 : w 2 = 14 + u 2 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
  obtain ⟨-, hsc, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  unfold Tile.Construction.Chain.RetentionHome.Lz at hsc
  have hhz : Tile.Construction.Chain.RetentionHome.hz code.tiles.length =
      (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) := rfl
  have hrb := rotate_bounds (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) w
    (17 * Tile.Construction.Chain.RetentionHome.hz code.tiles.length + 150)
    ⟨by rw [e0]; push_cast [← hC2] at hsc; omega, by rw [e0]; omega⟩
    ⟨by rw [e1]; omega, by rw [e1]; omega⟩
  rw [heq, context_centre]
  apply blockIndex_translate_centre_wide
  · exact hrb.1
  · exact hrb.2.1
  · have hz2 : (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w) 2 = w 2 := hrb.2.2
    rw [hz2, e2]
    omega

/-- Every slot of an even CBP row lies in `[-1,31]×[-1,20]×[0,7]`. -/
theorem even_slot_box (side : Fin 4) (odd : Bool) (hodd : odd = false) (b bp : Bool)
    {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  subst hodd
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false ∈
      Tile.Construction.Chain.LiftOutBox.bfData := by
    show Tile.Construction.Family.Select.evenData side ∈ _
    fin_cases side <;> simp [Tile.Construction.Family.Select.evenData,
        Tile.Construction.Chain.LiftOutBox.bfData]
  have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
  simp only [Bool.and_eq_true] at hB
  exact Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hx

/-- **Every anchored SELECT station lies in its receiver's cube.** -/
theorem selectCube : Tile.Construction.Labels.EnvelopeInduction.SelectCube code hcode hseed := by
  rintro role ⟨context, hw, -, hodd, hframe⟩
  have hs : role.word.sender = context.receiver := by rw [hw]; rfl
  rw [hs]
  have hbits : role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact selectWord_length context
  have hcol : role.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq role.column.isLt hbits
  have hloc : role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + role.station.localPosition := by
    unfold SelectStationRole.localPosition
    rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ role.column.isLt]
    rfl
  have hx := even_slot_box role.side role.odd hodd role.trace.row.b role.trace.row.bp
    (x := role.station.sourceSlot) (List.getElem_mem _)
  obtain ⟨x0, x1, y0, y1, z0, z1⟩ := hx
  have hl : role.station.localPosition = role.station.sourceSlot.1 := rfl
  unfold SelectStationRole.position
  rw [hframe, hloc, hl]
  apply select_point_cube
  · simp only [Pi.add_apply, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; omega

/-- **Every anchored SELECT extra / keyed-return role lies in its receiver's cube.** -/
theorem selectReturnCube : Tile.Construction.Labels.EnvelopeInduction.SelectReturnCube code hcode
    hseed := by
  rintro role ⟨context, hw, -, hodd, hframe⟩
  have hs : role.word.sender = context.receiver := by rw [hw]; rfl
  rw [hs]
  have hbits : role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact selectWord_length context
  unfold SelectReturnRole.position
  rw [hframe]
  have hm : role.localMove ∈ role.moves := List.get_mem _ _
  unfold SelectReturnRole.moves at hm
  cases hext : role.extra
  · rw [hext, if_neg Bool.false_ne_true] at hm
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves at hm
    obtain ⟨mv, hmv, hmeq⟩ := List.mem_map.mp hm
    have hfst : role.localMove.1 = mv.1 := by rw [← hmeq]
    have hroute : mv.1 ∈ (Tile.Construction.Passes.Out.BtermLiftJ.routeM
        (role.word.bits.length - 1)).map Prod.fst := by
      rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
      exact List.mem_map_of_mem (List.mem_append_left _ hmv)
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hroute
    obtain ⟨c, hc, hpc⟩ := List.mem_map.mp hroute
    have hc' : c ∈ Tile.Construction.Passes.Out.BtermLiftJ.cellsM (role.word.bits.length - 1) ++
        [Tile.Construction.Passes.Out.BtermLiftJ.headCell (role.word.bits.length - 1)] :=
            List.mem_append_left _ hc
    obtain ⟨cx0, cx1, cz0, cz1⟩ := Tile.Construction.Align.ApBox.ret_xz _ c hc'
    obtain ⟨cy0, cy1⟩ := Tile.Construction.Return.RetSep.ret_y _ c hc'
    have hm1 : ((role.word.bits.length - 1 : ℕ) : ℤ) =
        Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1 := by
      rw [hbits]; push_cast; ring
    rw [hm1] at cx1
    rw [hfst, ← hpc]
    obtain ⟨a, b, z⟩ := c
    apply select_point_cube
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_zero]
        at cx0 cx1 ⊢; omega
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_one,
        Matrix.cons_val_zero] at cy0 cy1 ⊢
      omega
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_two,
        Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons] at cz0 cz1 ⊢
      omega
  · rw [hext, if_pos rfl] at hm
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves at hm
    rw [List.mem_singleton] at hm
    have hcol : role.exit.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 :=
      lt_of_lt_of_eq role.exit.column.isLt hbits
    have hpos : role.localMove.1 = ![32 * (role.exit.column.val : ℤ), 0, 0] +
        Tile.Checker.TreeStock.pos 31 2 0 := by
      rw [hm]
      show Position.translate _ _ = _
      rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ role.exit.column.isLt]
      rfl
    rw [hpos]
    apply select_point_cube
    · simp [Tile.Checker.TreeStock.pos]; omega
    · simp [Tile.Checker.TreeStock.pos] <;> omega
    · simp [Tile.Checker.TreeStock.pos] <;> omega

end Tile.Construction.Select.Cube



end

end

-- source: Tile.Construction.Take.Classification
section

set_option autoImplicit false

namespace Tile.Construction.Take.Classification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead Tile.Construction.Passes.Cbp.TakeExclusion

theorem exit_extra_excl {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) {m : StringMove} (hm : m ∈ exit.extraMoves) :
    Excl m.2 := by
  simp only [Dispatch.CbpExit.extraMoves, List.mem_singleton] at hm
  subst hm
  exact ⟨nsTile_cbp _ _ _, fun i k => head_not_takePrime _ _ _ i k⟩

theorem exit_return_excl {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) {m : StringMove} (hm : m ∈ exit.returnMoves) :
    Excl m.2 := by
  simp only [Dispatch.CbpExit.returnMoves, List.mem_map] at hm
  obtain ⟨x, -, rfl⟩ := hm
  exact ⟨nsTile_keyed _ _ _ _, fun i k => keyed_not_takePrime _ _ _ _ i k⟩

theorem selectReturn_excl (role : SelectReturnRole) : Excl role.tile := by
  have hm : role.localMove ∈ role.moves := List.get_mem _ _
  unfold SelectReturnRole.tile
  unfold SelectReturnRole.moves at hm
  split at hm
  · exact exit_extra_excl role.exit hm
  · exact exit_return_excl role.exit hm

/-- **No registered source tile is the SEED centre.** -/
theorem source_nsTile {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (src : AuthSource code hcode hseed) : NSTile src.move.2 := by
  cases src with
  | receiver context role => exact (receiver_excl hcode hseed context role).1
  | selectStation role choice => exact nsTile_cbp _ _ _
  | selectReturn role choice => exact (selectReturn_excl role).1
  | dispatch role => exact (dispatch_excl role.source role.localMove (List.getElem_mem _)).1
  | outgoing role =>
      exact (outgoing_excl role.frame.turn role.source role.localMove (List.getElem_mem _)).1

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- The tile of every nonseed occurrence of an authenticated history is not the SEED centre. -/
theorem occurrence_ne_sourceCentre {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence) :
    (history.placement child).tile ≠
        Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre := by
  have htile : (ancestry.registration child).source.move.2 = (history.placement child).tile :=
    congrArg Prod.snd (ancestry.registration child).node_eq
  rw [← htile]
  exact (source_nsTile _).ne_sourceCentre

/-- **(C) No seed-centre birth**, the exact statement consumed by first-decode legality. -/
theorem noSeedCentreBirth : Tile.Construction.Invariant.FirstDecodeLocal.NoSeedCentreBirth code
    hcode hseed := by
  intro finish history raw ancestry child
  change Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseed
      (history.placement child).tile = none
  unfold Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf
  rw [if_neg (occurrence_ne_sourceCentre code hcode hseed ancestry child)]

/-- **No fresh seed centre** (an earlier draft B's residual) from birth authentication: the
installed layout's `seedOf` is the prime decoder's seed table (definitionally,
`Tile.Construction.Platform.Construction.layout_eq_positional`), and no nonseed occurrence carries
the SEED centre. -/
theorem noFreshSeedCentre_of (auth : Tile.Construction.Passes.Cbp.Adm0.BirthAuthentication code
    hcode hseed) :
    Tile.Construction.Invariant.RootOwnership.NoFreshSeedCentre code hcode hseed := by
  intro source history o block _
  obtain ⟨raw, ancestry, -⟩ := auth source history
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]
  exact noSeedCentreBirth code hcode hseed ancestry o

end Tile.Construction.Take.Classification



end

-- source: Tile.Construction.Dispatch.Anchor
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Anchor

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece PieceJoin)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The owner of a dispatch occurrence is its root's sender. -/
theorem owner_eq (r : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    r.owner = r.source.root.word.sender := by
  rcases r with ⟨ref,parent,source,index,choice,ce⟩
  cases source <;> rfl

end Tile.Construction.Dispatch.Anchor



end

end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

theorem six_le_recsFrom (c : Content) (mk : Marks) : ∀ (r k : ℕ),
    6 * k ≤ (bits (recsFrom c mk r k)).length
  | _, 0 => by simp [recsFrom]
  | r, k + 1 => by
    have ih := six_le_recsFrom c mk (r + 1) k
    have h6 : (bits [Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))]).length = 6 :=
      rfl
    simp only [recsFrom, recSyms, bits_append, bits_cons, List.length_append] at ih ⊢
    have : (Tile.Construction.Select.Select.encF
        (Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r)))).length = 6 := rfl
    omega

theorem six_n_le_render (c : Content) (mk : Marks) : 6 * c.n ≤ (bits (render c mk)).length := by
  have h := six_le_recsFrom c mk 1 c.n
  simp only [render, bits_append, bits_cons, List.length_append]
  omega

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The record count of an anchored root is below its word length. -/
theorem content_n_le {root : Root} (h : AnchoredRoot code hcode hseed root) :
    root.content.n ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
  have hl := anchored_length h
  rw [root.word_eq, List.length_cons] at hl
  have := six_n_le_render root.content
    (Tile.Construction.Passes.Out.CarriedWord.stage root.live root.chosen.val root.content.n 0)
  omega

/-- **A local point of an anchored root's frame in the SELECT/dispatch box is in the
owner's cube.** -/
theorem root_point_cube {root : Root} (h : AnchoredRoot code hcode hseed root) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -100 ≤ u 1 ∧ u 1 ≤ 34 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) +
        180)
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.frame.place u) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  obtain ⟨context, before, hw, -, -, hf, -, hsender, -, -, hframe⟩ := h
  rw [hframe, hf, hsender, hw]
  exact Tile.Construction.Select.Cube.select_point_cube context u h0 h1 h2

/-- The scale facts used by every piece: `32 L + 501 ≤ 17 h`. -/
theorem scale_bound (n : ℕ) :
    32 * ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 565 ≤ 17 *
        (Tile.Construction.Model.Scale.heightR5 n : ℤ) := by
  obtain ⟨-, hsc, -, -⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Tile.Construction.Chain.RetentionHome.Lz Tile.Construction.Chain.RetentionHome.hz at hsc
  rw [← hC2] at hsc
  push_cast at hsc
  omega

theorem mem_elbowSlots : ∀ (l : List Tile.Construction.Select.Select.Slot)
    (x : Tile.Construction.Select.Select.Slot),
    x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots l → ∃ y ∈ l, x.1 = y.1 ∨ x.1 = y.1 +
        Tile.Construction.Select.Select.pos 0 0 1
  | a :: b :: c :: rest, x, hx => by
    unfold Tile.Construction.Passes.Cbp.Elbow.elbowSlots at hx
    split_ifs at hx with h
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact ⟨a, by simp, Or.inl rfl⟩
      · exact ⟨a, by simp, Or.inr rfl⟩
      · exact ⟨c, by simp, Or.inl rfl⟩
      · exact ⟨x, by simp [hx], Or.inl rfl⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x, by simp, Or.inl rfl⟩
      · obtain ⟨y, hy, he⟩ := mem_elbowSlots (b :: c :: rest) x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, he⟩
  | [], x, hx => ⟨x, hx, Or.inl rfl⟩
  | [_], x, hx => ⟨x, hx, Or.inl rfl⟩
  | [_, _], x, hx => ⟨x, hx, Or.inl rfl⟩

/-- Every slot of an installed CBP row (either parity) lies in `[-1,31]×[-1,20]×[0,8]`. -/
theorem cbp_slot_box (side : Fin 4) (odd b bp : Bool) {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 8 := by
  cases odd
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := Tile.Construction.Select.Cube.even_slot_box side false rfl b
      bp hx
    exact ⟨h0, h1, h2, h3, h4, by omega⟩
  · have hx' : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots b bp) := hx
    obtain ⟨y, hy, he⟩ := mem_elbowSlots _ x hx'
    have hD : Tile.Construction.Family.Select.oddData side ∈
        Tile.Construction.Chain.LiftOutBox.bfData := by
      fin_cases side <;> simp [Tile.Construction.Family.Select.oddData,
          Tile.Construction.Chain.LiftOutBox.bfData]
    have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
    simp only [Bool.and_eq_true] at hB
    obtain ⟨y0, y1, y2, y3, y4, y5⟩ := Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hy
    rcases he with he | he
    · rw [he]; exact ⟨y0, y1, y2, y3, y4, by omega⟩
    · rw [he]
      simp only [Pi.add_apply, Tile.Construction.Select.Select.pos, Matrix.cons_val_zero,
          Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      omega

theorem phaseWord_length {root : Root} (h : AnchoredRoot code hcode hseed root) (k : ℕ) :
    (root.phaseWord k).bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 := by
  show (root.rawPhaseWord k).length = _
  rw [rawPhaseWord_length, anchored_length h]

theorem fupWord_length {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9) :
    (root.fupWord pass).bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 := by
  show (root.rawPhaseWord (root.content.n + 1)).length = _
  rw [rawPhaseWord_length, anchored_length h]

theorem fanWord_length {root : Root} (h : AnchoredRoot code hcode hseed root) :
    root.fanWord.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
  show (root.rawPhaseWord (root.content.n + 1)).length = _
  rw [rawPhaseWord_length, anchored_length h]

/-- The station origin of a westward-pitch driver is `32 c` east of the first station. -/
theorem stationOrigin_coords {Lb : Type} [DecidableEq Lb]
    (D : Tile.Construction.Passes.Driver.Driver 3 Lb) (h0 : D.shift 0 = -32)
    (h1 : D.shift 1 = 0) (h2 : D.shift 2 = 0) (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 0 = 32 * (c : ℤ) ∧
      Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 1 = 0 ∧
        Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, len = c + 1 + k := ⟨len - c - 1, by omega⟩
  have e1 : c + 1 + k - 1 = c + k := by omega
  have e2 : c + k - c = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply] <;>
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp only [h0, h1, h2] <;> push_cast <;> ring

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

theorem cbpStation_cube (c : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits c)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpStation root phase c trace).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.phaseFrame phase.val).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (phaseWord_length h phase.val)
  simp only [SourcePiece.moves] at hm
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := cbp_slot_box _ _ _ _ hslot
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place, Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ c.isLt]
  apply root_point_cube h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem cbpExtra_cube
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit (root.phaseWord phase.val)
        root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
        {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpExtra root phase exit key).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.phaseFrame phase.val).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hc : exit.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq exit.column.isLt (phaseWord_length h phase.val)
  simp only
      [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
    List.mem_singleton] at hm
  subst hm
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place, Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ exit.column.isLt]
  apply root_point_cube h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem cbpReturn_cube
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit (root.phaseWord phase.val)
        root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
        {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpReturn root phase exit key).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.phaseFrame phase.val).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hlen := phaseWord_length h phase.val
  simp only
      [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves]
      at hm
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
  have hroute : mv.1 ∈ (Tile.Construction.Passes.Out.BtermLiftJ.routeM
      ((root.phaseWord phase.val).bits.length - 1)).map Prod.fst := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
    exact List.mem_map_of_mem (List.mem_append_left _ hmv)
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hroute
  obtain ⟨c, hc, hpc⟩ := List.mem_map.mp hroute
  have hc' : c ∈ Tile.Construction.Passes.Out.BtermLiftJ.cellsM
      ((root.phaseWord phase.val).bits.length - 1) ++
      [Tile.Construction.Passes.Out.BtermLiftJ.headCell ((root.phaseWord phase.val).bits.length -
          1)] :=
    List.mem_append_left _ hc
  obtain ⟨cx0, cx1, cz0, cz1⟩ := Tile.Construction.Align.ApBox.ret_xz _ c hc'
  obtain ⟨cy0, cy1⟩ := Tile.Construction.Return.RetSep.ret_y _ c hc'
  have hm1 : (((root.phaseWord phase.val).bits.length - 1 : ℕ) : ℤ) =
      Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1 := by
    rw [hlen]; push_cast; ring
  rw [hm1] at cx1
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place]
  dsimp only
  rw [← hpc]
  obtain ⟨a, b, z⟩ := c
  apply root_point_cube h <;>
    simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos]
        at cx0 cx1 cy0 cy1 cz0 cz1 ⊢ <;> omega

end CBP

/-- Every FUP table entry has `x ∈ [-3,32]`, `y ∈ [-1,25]`, `z ∈ [-1,18]`. -/
theorem fup_entry_box (j : Fin 9) (p : Bool) (a : Tile.Construction.Passes.Fup.SeamTables.PieceId)
    {e : Tile.Construction.Passes.Fup.PieceGenerated.Entry}
        (he : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf j p a) :
    -3 ≤ e.1 ∧ e.1 ≤ 32 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 18 := by
  obtain ⟨x0, x1⟩ := Tile.Construction.Passes.Fup.SeamTables.pieceOf_x j p a e he
  obtain ⟨y0, y1, z0, z1⟩ := Tile.Construction.Intake.DispEnvTail.fup_yz j p a e he
  exact ⟨x0, x1, y0, y1, z0, z1⟩

/-- A FUP frame point is the root frame at the FUP base plus the pass offset. -/
theorem fupFrame_place (root : Root) (pass : Fin 9) (u : Position 3) :
    (root.fupFrame pass).place u = root.frame.place
      (Tile.Checker.TreeStock.pos 0 (17 * ((root.content.n + 2 : ℕ) : ℤ)) 0 +
        (Tile.Construction.Passes.Fup.Stage.ofsAt 0 pass.val + u)) := by
  unfold Root.fupFrame Root.fupFirstFrame
  rw [shift_place, shift_place]

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

/-- The common FUP finish: an entry `e` at an offset `o` of the FUP pass frame. -/
theorem fup_point_cube (o : Position 3) {e : Tile.Construction.Passes.Fup.PieceGenerated.Entry}
    (ho0 : 0 ≤ o 0 ∧ o 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 32)
    (ho1 : o 1 = 0) (ho2 : o 2 = 0)
    (he : -3 ≤ e.1 ∧ e.1 ≤ 32 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 18) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.fupFrame pass).place
          (Position.translate o (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry e).1)) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := he
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 pass.val
  have hn := content_n_le h
  have hp := pass.isLt
  have hsc := scale_bound code.tiles.length
  rw [fupFrame_place]
  apply root_point_cube h <;>
    simp only [Pi.add_apply, Position.translate_apply, f0, f1, f2, ho1, ho2,
      Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_zero,
      Tile.Construction.Passes.Fup.PieceGenerated.cellPos_one,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_two,
      Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell] <;>
    simp [Tile.Checker.TreeStock.pos] <;> omega

theorem fupStation_cube (c : Fin (root.fupWord pass).bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupStation root pass c).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.fupFrame pass).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (fupWord_length h pass)
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass)
      (if (root.fupWord pass).bits[c.val]'c.isLt then .st1 else .st0) := by
    cases hb : (root.fupWord pass).bits[c.val]'c.isLt <;> rw [hb] at he <;> exact he
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fup.All.fupDriver
      (root.fupParity pass))
    rfl rfl rfl _ _ c.isLt
  exact fup_point_cube h pass _ ⟨by omega, by omega⟩ o1 o2 (fup_entry_box _ _ _ he')

theorem fupPrefix_cube {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupPrefix root pass).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.fupFrame pass).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hlen := fupWord_length h pass
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .pre :=
      he
  rw [columnOrigin_coords _ _ (by omega)]
  refine fup_point_cube h pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;>
    simp [hlen] <;> omega

theorem fupSegment_cube (segment : Fin (root.fupWord pass).bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupSegment root pass segment).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.fupFrame pass).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hlen := fupWord_length h pass
  have hs := segment.isLt
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass)
      (if decide (segment.val = 0) then .segE else .segW) := by
    cases hb : decide (segment.val = 0) <;> rw [hb] at he <;> exact he
  set k := (root.fupWord pass).bits.length - 1 - segment.val with hkv
  have hk : (k : ℤ) + segment.val + 1 = (Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length : ℤ) + 2 := by
    have : k + segment.val + 1 = (root.fupWord pass).bits.length := by omega
    exact_mod_cast this.trans hlen
  have hor : ∀ i, (Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).origin
      k i =
      (k : ℤ) * (Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).shift
          i :=
    fun i => Tile.Construction.Passes.Driver.Driver.origin_apply _ _ i
  refine fup_point_cube h pass _ ⟨?_, ?_⟩ ?_ ?_ (fup_entry_box _ _ _ he') <;>
    rw [hor] <;> simp [Tile.Construction.Passes.Fup.Route.routeDriver,
                    Tile.Construction.Passes.Fup.PieceGenerated.pos] <;> omega

theorem fupHead_cube {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupHead root pass).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((root.fupFrame pass).place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .head :=
      he
  refine fup_point_cube h pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;> simp <;> omega

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

/-- Segment cells, either kind (`first` or not): `y ∈ [8,19]`, `z ∈ [-44,9]`. -/
theorem segment_yz_any (p first : Bool) (j : ℕ)
    (a : PhysicalMove 3 Tile.Construction.Passes.Fan.Core.Label)
    (ha : a ∈ segmentPiece p first j) :
    8 ≤ a.1 1 ∧ a.1 1 ≤ 19 ∧ -44 ≤ a.1 2 ∧ a.1 2 ≤ 9 := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hmain | hfork
  · rcases List.mem_append.mp hmain with hlower | hwest
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hlower
      have hc : ∀ r ∈ lowerCorners first (routeColumn j),
          8 ≤ r.2.1 ∧ r.2.1 ≤ 19 ∧ -44 ≤ r.2.2 ∧ r.2.2 ≤ 9 := by
        cases first <;> simp [lowerCorners]
      have hq := Tile.Construction.Intake.DispEnvTail.polyline_yz_bounds _ 8 19 (-44) 9 hc
        (point (lowerPoints first (routeColumn j)) i) (List.getElem_mem i.isLt)
      simpa [serialPiece, Tile.Checker.TreeStock.pos] using hq
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hwest
      simp [Tile.Checker.TreeStock.pos]
  · simp only [List.mem_singleton] at hfork
    subst a
    simp [Tile.Checker.TreeStock.pos]

/-- Tail cells at column `x`: `x ∈ [x, x+1]`, `y ∈ [2,8]`, `z ∈ [0,5]`. -/
theorem tail_box (p : Bool) (x : ℤ)
    (a : PhysicalMove 3 Tile.Construction.Passes.Fan.Core.Label) (ha : a ∈ tailPiece p x) :
    x ≤ a.1 0 ∧ a.1 0 ≤ x + 1 ∧ 2 ≤ a.1 1 ∧ a.1 1 ≤ 8 ∧ 0 ≤ a.1 2 ∧ a.1 2 ≤ 5 := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
  have hmem : point (tailPoints x) i ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline
      [(x,2,0), (x,2,5), (x+1,2,5), (x+1,8,5), (x,8,5)] :=
    List.dropLast_subset _ (List.getElem_mem i.isLt)
  have hxy := Tile.Construction.Passes.Delay.StageGeometry.polyline_xy_bounds _ x (x+1) 2 8
    (by intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _ hmem
  have hyz := Tile.Construction.Intake.DispEnvTail.polyline_yz_bounds _ 2 8 0 5
    (by intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _ hmem
  simp only [serialPiece, Tile.Checker.TreeStock.pos]
  simp
  omega

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

/-- The common FAN finish: a local point `q` of the FAN frame. -/
theorem fan_point_cube (q : Position 3)
    (h0 : -3 ≤ q 0 ∧ q 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 64)
    (h1 : -1 ≤ q 1 ∧ q 1 ≤ 25) (h2 : -44 ≤ q 2 ∧ q 2 ≤ 11) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.fanFrame.place q) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 9
  have hn := content_n_le h
  have hsc := scale_bound code.tiles.length
  rw [fanFrame_place]
  apply root_point_cube h <;>
    simp only [Pi.add_apply, f0, f1, f2] <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem fanStation_cube (c : Fin root.fanWord.bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanStation root c).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.fanFrame.place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (fanWord_length h)
  simp only [SourcePiece.moves] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  have hq' : q ∈ (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).template
      (root.fanStateAt c.val)
      (root.fanWord.bits[c.val]'c.isLt) := hq
  obtain ⟨g0, g1, -, -⟩ := Tile.Construction.Passes.Fan.Driver.template_geometry _ _ _ q hq'
  obtain ⟨⟨y1, y2, z1, z2⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.station_box _ _ _ q hq'
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fan.Driver.fanDriver
      root.fanParity)
    rfl rfl rfl _ _ c.isLt
  apply fan_point_cube h <;> simp only [Position.translate_apply, o0, o1, o2] <;> omega

theorem fanReset_cube (live : root.fanFinalState = .done)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanReset root live).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.fanFrame.place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  have hlen := fanWord_length h
  have hx : ((root.fanWord.bits.length - 1 : ℕ) : ℤ) =
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) + 1 := by
    rw [hlen]; push_cast; ring
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset] at hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  rcases List.mem_append.mp hr with hr | hseg
  · rcases List.mem_append.mp hr with htail | hfork
    · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := tail_box _ _ r htail
      rw [hx] at a0 a1
      apply fan_point_cube h <;> dsimp only <;> omega
    · simp only [List.mem_singleton] at hfork
      subst hfork
      apply fan_point_cube h <;> simp [Tile.Checker.TreeStock.pos, hx] <;> omega
  · obtain ⟨i, hi, hrs⟩ := List.mem_flatMap.mp hseg
    have hi' : i < root.fanWord.bits.length := List.mem_range.mp (List.mem_reverse.mp hi)
    obtain ⟨x0, x1⟩ := Tile.Construction.Passes.Fan.SegmentSeparation.segment_x_bounds _ _ _ r hrs
    obtain ⟨y0, y1, z0, z1⟩ := segment_yz_any _ _ _ r hrs
    have hi2 : (i : ℤ) + 1 ≤ (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        2 := by
      have : i + 1 ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by omega
      exact_mod_cast this
    simp only [routeColumn] at x0 x1
    apply fan_point_cube h <;> dsimp only <;> split_ifs at x1 <;> push_cast at x0 x1 <;> omega

theorem fanHead_cube (live : root.fanFinalState = .done)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanHead root live).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.fanFrame.place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead] at hm
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  have hpos : (Tile.Checker.TreeStock.pos (point (headPoints (-1)) i).1
      (point (headPoints (-1)) i).2.1 (point (headPoints (-1)) i).2.2) =
        Tile.Construction.Passes.Fan.HeadSegments.headPositionNat i.val := by
    unfold Tile.Construction.Passes.Fan.HeadSegments.headPositionNat
    rw [dif_pos i.isLt]
    rfl
  obtain ⟨⟨b0, b1, b2, b3, b4, b5⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.head_box i.val i.isLt
  dsimp only
  rw [hpos]
  apply fan_point_cube h <;> omega

theorem fanGate_cube (live : root.fanFinalState = .done) (bay : Fin 3)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanGate root live bay).moves) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (root.fanFrame.place m.1) =
      Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender := by
  simp only [SourcePiece.moves, List.mem_singleton] at hm
  subst hm
  have hz : -42 ≤ Tile.Construction.Passes.Fan.Core.bayZ bay ∧
      Tile.Construction.Passes.Fan.Core.bayZ bay ≤ 0 := by
    unfold Tile.Construction.Passes.Fan.Core.bayZ; split_ifs <;> omega
  apply fan_point_cube h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

end FAN

/-- **Every piece of an anchored dispatch root lies in the owner's cube.** -/
theorem dispatchCube : Tile.Construction.Dispatch.Anchor.DispatchCube code hcode hseed := by
  intro role hroot
  rcases role with ⟨ref, parent, source, index, choice, ce⟩
  have hm : source.moves[index.val]'index.isLt ∈ source.moves := List.getElem_mem _
  show Blocks.blockIndex _ (source.frame.place (source.moves[index.val]'index.isLt).1) =
    Tile.Construction.Encoding.GridLayout.slice.embed source.word.sender
  cases source with
  | cbpStation root phase c trace => exact cbpStation_cube hroot phase c trace hm
  | cbpExtra root phase exit key => exact cbpExtra_cube hroot phase exit key hm
  | cbpReturn root phase exit key => exact cbpReturn_cube hroot phase exit key hm
  | fupStation root pass c => exact fupStation_cube hroot pass c hm
  | fupPrefix root pass => exact fupPrefix_cube hroot pass hm
  | fupSegment root pass segment => exact fupSegment_cube hroot pass segment hm
  | fupHead root pass => exact fupHead_cube hroot pass hm
  | fanStation root c => exact fanStation_cube hroot c hm
  | fanReset root live => exact fanReset_cube hroot live hm
  | fanHead root live => exact fanHead_cube hroot live hm
  | fanGate root live bay => exact fanGate_cube hroot live bay hm

theorem cleanRootObligations_of (h : CleanRootResiduals) :
    Tile.Construction.Invariant.RootOwnership.CleanRootObligations := by
  intro certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth
  obtain ⟨⟨out⟩, roots, fresh, sponsor⟩ :=
    h certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth
  exact ⟨registrationEnvelope_of_outgoing out roots, fresh, sponsor⟩

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Invariant.CleanRootReduced
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.CleanRootReduced

open Tile.ATAM Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

/-- **The exact type of `I2Open.finite_clean_and_root_ownership`** from the two residuals. -/
theorem finite_clean_and_root_ownership_of_two (h : CleanRootTwoResiduals) :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed :=
  Tile.Construction.Invariant.RootOwnership.finite_clean_and_root_ownership_of
    (Tile.Construction.Dispatch.Cube.cleanRootObligations_of
      (fun certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth =>
        let hr := h certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth
        ⟨hr.1, hr.2.1, Tile.Construction.Take.Classification.noFreshSeedCentre_of code hcode hseed
            hbirth,
          hr.2.2⟩))

end Tile.Construction.Invariant.CleanRootReduced



end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem BackedBelow.trans {o o' : history.NonseedOccurrence} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    {w : ExactDecoderWitness code hcode hseed finish block target}
    (h : BackedBelow raw o w) (hanc : Anc raw o o') : BackedBelow raw o' w := by
  intro cell hcell
  rcases h cell hcell with hs | ⟨x, hpos, hx, hlt⟩
  · exact Or.inl hs
  · exact Or.inr ⟨x, hpos, hx.trans hanc, lt_of_lt_of_le hlt (anc_rank_le hanc)⟩

/-- **`RootsCanonical`** (consumer 5, `RenderedEq` form). -/
theorem rootsCanonical (F : ChainFacts code hcode hseed) :
    Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed := by
  intro source history raw ancestry _materials child
  have hinv := inv_all F ancestry child
  generalize hs : (ancestry.registration child).source = s at hinv ⊢
  cases s with
  | dispatch d => exact hinv.2.1
  | _ => trivial

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Transport.FirstOpening
section

set_option autoImplicit false

namespace Tile.Construction.Transport.FirstOpening

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.SourceAncestry Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderPrime

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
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

/-- Embedded neighbouring blocks are adjacent. -/
theorem embed_adjacent (y : Position 2) (e : Direction 2) :
    Geometry.Adjacent (Tile.Construction.Encoding.GridLayout.slice.embed y)
      (Tile.Construction.Encoding.GridLayout.slice.embed (Position.translate e.step y)) := by
  obtain ⟨ax, sg⟩ := e
  refine ⟨⟨⟨ax.val, by have := ax.isLt; omega⟩, sg⟩, ?_⟩
  change Tile.Construction.Encoding.GridLayout.slice.embed (Direction.step ⟨ax, sg⟩ + y) =
    Direction.step _ + Tile.Construction.Encoding.GridLayout.slice.embed y
  rw [map_add]
  congr 1
  fin_cases ax <;> cases sg <;> (ext i; fin_cases i <;> rfl)

/-- A block and its face neighbour across `f` are adjacent. -/
theorem adjacent_vec (b : Position 3) (f : Fin 4) :
    Geometry.Adjacent b (b + Tile.Construction.Chain.RetentionHome.vec
        (Tile.Construction.Chain.RetentionCommit.dirOf f)) := by
  fin_cases f
  · refine ⟨⟨1, .positive⟩, ?_⟩
    ext i; fin_cases i <;> simp [Position.translate, Tile.Construction.Chain.RetentionHome.vec,
        Tile.Construction.Chain.RetentionCommit.dirOf,
      Direction.step, AxisSign.coefficient, Pi.single_apply, add_comm]
  · refine ⟨⟨0, .positive⟩, ?_⟩
    ext i; fin_cases i <;> simp [Position.translate, Tile.Construction.Chain.RetentionHome.vec,
        Tile.Construction.Chain.RetentionCommit.dirOf,
      Direction.step, AxisSign.coefficient, Pi.single_apply, add_comm]
  · refine ⟨⟨1, .negative⟩, ?_⟩
    ext i; fin_cases i <;> simp [Position.translate, Tile.Construction.Chain.RetentionHome.vec,
        Tile.Construction.Chain.RetentionCommit.dirOf,
      Direction.step, AxisSign.coefficient, Pi.single_apply, add_comm]
  · refine ⟨⟨0, .negative⟩, ?_⟩
    ext i; fin_cases i <;> simp [Position.translate, Tile.Construction.Chain.RetentionHome.vec,
        Tile.Construction.Chain.RetentionCommit.dirOf,
      Direction.step, AxisSign.coefficient, Pi.single_apply, add_comm]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The centre is a cell of every witness. -/
theorem center_mem_cells {st : (simulator code hcode hseed).State} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center ∈ w.cells := by
  cases w <;> simp [ExactDecoderWitness.cells]

/-- **`FirstOpeningSponsor`** from the chain facts and `BirthAuthentication`. -/
theorem firstOpeningSponsor (F : ChainFacts code hcode hseed)
    (hBA : Tile.Construction.Passes.Cbp.Adm0.BirthAuthentication code hcode hseed) :
    Tile.Construction.Invariant.RootOwnership.FirstOpeningSponsor code hcode hseed := by
  intro before hfin _hstate p tile hcan hvac
  obtain ⟨pl, hpos, htile⟩ : ∃ pl : (simulator code hcode hseed).Placement,
      pl.position = p ∧ pl.tile = tile := ⟨⟨p, tile⟩, rfl, rfl⟩
  subst hpos
  subst htile
  obtain ⟨placements, run⟩ :=
    System.PlacementRun.exists_of_finiteProduces (simulator code hcode hseed) hfin
  have run' := System.PlacementRun.snoc (simulator code hcode hseed) run (placement := pl) hcan rfl
  have hafter : ((simulator code hcode hseed).attachState before pl.position pl.tile hcan).1 =
      before.1.place pl.position pl.tile :=
    (simulator code hcode hseed).attachState_val before pl.position pl.tile hcan
  obtain ⟨raw, ancestry, -⟩ := hBA _ (SourceHistory.finite (placements ++ [pl]) run')
  -- the new occurrence
  obtain ⟨o, ho⟩ : ∃ o : Fin (placements ++ [pl]).length, o.val = placements.length :=
    ⟨⟨placements.length, by simp⟩, rfl⟩
  have hpo : ((SourceHistory.finite (placements ++ [pl]) run').placement o).position =
      pl.position := by
    change ((placements ++ [pl]).get o).position = pl.position
    rw [List.get_eq_getElem, List.getElem_concat_length ho]
  -- every other occurrence is a placement of `before`'s run
  have hpresent : ∀ x : Fin (placements ++ [pl]).length, x ≠ o →
      before.1 ((SourceHistory.finite (placements ++ [pl]) run').placement x).position =
        some ((SourceHistory.finite (placements ++ [pl]) run').placement x).tile := by
    intro x hx
    have hxlt : x.val < placements.length := by
      have h1 := x.isLt
      simp only [List.length_append, List.length_singleton] at h1
      have hne : x.val ≠ placements.length := fun h => hx (Fin.ext (h.trans ho.symm))
      omega
    change before.1 ((placements ++ [pl]).get x).position =
      some ((placements ++ [pl]).get x).tile
    rw [List.get_eq_getElem, List.getElem_append_left hxlt]
    exact run.final_value_of_mem (simulator code hcode hseed) (List.getElem_mem _)
  have hvacB : ∀ q, Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      q =
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) pl.position →
          before.1 q = none :=
    fun q hq => hvac q ((Blocks.mem_cells_iff _ _ _).mpr hq)
  have hnot : ∀ x : Fin (placements ++ [pl]).length, x ≠ o →
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          ((SourceHistory.finite (placements ++ [pl]) run').placement x).position ≠
        Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
            pl.position := by
    intro x hx heq
    have h := hpresent x hx
    rw [hvacB _ heq] at h
    cases h
  have hseedsub : Configuration.IsSubconfiguration (simulator code hcode hseed).seed before.1 :=
    System.Produces.isSubconfiguration (simulator code hcode hseed) (Or.inl hfin)
  have hsub : Configuration.IsSubconfiguration before.1
      ((simulator code hcode hseed).attachState before pl.position pl.tile hcan).1 := by
    rw [hafter]
    intro q t h
    by_cases hq : q = pl.position
    · subst hq; rw [hcan.2.1] at h; cases h
    · rw [Configuration.place_of_ne _ _ hq]; exact h
  -- a witness backed below `o` has all its cells in `before`
  have hpresW : ∀ (b : Position 2) (t : TileType 2 (GluePort code.Label))
      (w : ExactDecoderWitness code hcode hseed
        ((simulator code hcode hseed).attachState before pl.position pl.tile hcan) b t),
      BackedBelow raw o w → ∀ cell ∈ w.cells, before.1 (cellPos b cell) ≠ none := by
    intro b t w hw cell hcell
    rcases hw cell hcell with hs | ⟨a, hapos, -, hlt⟩
    · intro hnone
      cases hsc : (simulator code hcode hseed).seed (cellPos b cell) with
      | none => exact hs hsc
      | some τ =>
        have := hseedsub _ _ hsc
        rw [hnone] at this
        cases this
    · have hao : a ≠ o := by
        intro h
        rw [h] at hlt
        exact lt_irrefl _ hlt
      have := hpresent a hao
      rw [hapos] at this
      rw [this]
      exact Option.some_ne_none _
  have hrep : ∀ (b : Position 2) (t : TileType 2 (GluePort code.Label))
      (w : ExactDecoderWitness code hcode hseed
        ((simulator code hcode hseed).attachState before pl.position pl.tile hcan) b t),
      BackedBelow raw o w →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          before.1 b = some t :=
    fun b t w hw => (w.of_present before hsub (hpresW b t w hw)).represented_eq
  -- the registration of the new tile
  have hinv := inv_all F ancestry o
  have hnode := (ancestry.registration o).node_eq
  rw [hpo] at hnode
  generalize hs : (ancestry.registration o).source = s at hinv hnode
  cases s with
  | receiver r role =>
    have hm : role.move.1 = pl.position := congrArg Prod.fst hnode
    have hB : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        pl.position =
        Tile.Construction.Encoding.GridLayout.slice.embed r.receiver := by
      rw [← hm]
      exact Tile.Construction.Intake.ReceiverCube.receiverCube (code := code) (hcode := hcode)
          (hseed := hseed) r role
    obtain ⟨head, -, ⟨col, idx, hhead, -, -⟩, -, p', s', hp', -, -, b, hb, w, hback⟩ := hinv
    have hho : head = o := by
      by_contra hne
      apply hnot head hne
      have hn := (ancestry.registration head).node_eq
      rw [hhead] at hn
      have hm' : (ReceiverRole.q6 (hcode := hcode) (hseed := hseed) col idx).move.1 =
          ((SourceHistory.finite (placements ++ [pl]) run').placement head).position :=
              congrArg Prod.fst hn
      rw [← hm', hB]
      exact Tile.Construction.Intake.ReceiverCube.receiverCube (code := code) (hcode := hcode)
          (hseed := hseed) r
        (.q6 col idx)
    rw [hho] at hback
    have hrepb := hrep _ _ w hback
    refine ⟨b, (Configuration.mem_support _ _).mpr (by rw [hrepb]; exact Option.some_ne_none _), ?_⟩
    rw [hB, hb]
    exact Or.inr (embed_adjacent r.receiver (Tile.Construction.Select.CarriedWordSelection.segDir
        s'))
  | selectStation role choice =>
    exfalso
    obtain ⟨src, context, index, -, hsrc, hw, hsd, hodd, hfr⟩ :=
      select_station_ancestor ancestry o role choice hs
    have hne : src ≠ o := by
      intro h
      rw [h, hs] at hsrc
      cases hsrc
    apply hnot src hne
    have hn := (ancestry.registration src).node_eq
    rw [hsrc] at hn
    have hm' : (ReceiverRole.cd (hcode := hcode) (hseed := hseed) index).move.1 =
        ((SourceHistory.finite (placements ++ [pl]) run').placement src).position :=
            congrArg Prod.fst hn
    have hpos : role.position = pl.position := congrArg Prod.fst hnode
    rw [← hm', ← hpos,
      Tile.Construction.Intake.ReceiverCube.receiverCube (code := code) (hcode := hcode)
          (hseed := hseed) context
        (.cd index),
      Tile.Construction.Select.Cube.selectCube (code := code) (hcode := hcode) (hseed := hseed) role
        ⟨context, hw, hsd, hodd, hfr⟩, hw]
    rfl
  | selectReturn role choice =>
    exfalso
    obtain ⟨src, context, index, hrs, hsrc, hw, hsd, hodd, hfr⟩ :=
      Tile.Construction.Select.Input.select_return_input ancestry o role choice hs
    have hne : src ≠ o := by
      intro h
      rw [h] at hrs
      exact lt_irrefl _ hrs
    apply hnot src hne
    have hn := (ancestry.registration src).node_eq
    rw [hsrc] at hn
    have hm' : (ReceiverRole.cd (hcode := hcode) (hseed := hseed) index).move.1 =
        ((SourceHistory.finite (placements ++ [pl]) run').placement src).position :=
            congrArg Prod.fst hn
    have hpos : role.position = pl.position := congrArg Prod.fst hnode
    rw [← hm', ← hpos,
      Tile.Construction.Intake.ReceiverCube.receiverCube (code := code) (hcode := hcode)
          (hseed := hseed) context
        (.cd index),
      Tile.Construction.Select.Cube.selectReturnCube (code := code) (hcode := hcode)
          (hseed := hseed) role
        ⟨context, hw, hsd, hodd, hfr⟩, hw]
    rfl
  | dispatch d =>
    exfalso
    obtain ⟨hA, -, a, ha, -, b, hb, w, hback⟩ := hinv
    have hpos : d.position = pl.position := congrArg Prod.fst hnode
    have hB : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        pl.position =
        Tile.Construction.Encoding.GridLayout.slice.embed b := by
      rw [← hpos, Tile.Construction.Dispatch.Cube.dispatchCube (code := code) (hcode := hcode)
          (hseed := hseed)
        d hA, Tile.Construction.Dispatch.Anchor.owner_eq, ← hb]
    apply hpresW _ _ w hback _ (center_mem_cells w)
    apply hvacB
    rw [hB]
    exact Blocks.blockIndex_cellOf _ _ _
  | outgoing x =>
    obtain ⟨ρ, bay, φ, φd, hφ, hroot, hancφ, hO⟩ := hinv
    have hpos : x.position = pl.position := congrArg Prod.fst hnode
    have hown := F.owner ρ bay x hO
    have henv := F.envelope ρ bay x hO
    rw [hown, hpos] at henv
    have ihφ := inv_all F ancestry φ
    rw [hφ] at ihφ
    change DispatchInv raw φ φd.source.root at ihφ
    rw [hroot] at ihφ
    obtain ⟨-, -, a, ha, -, b, hb, w, hback⟩ := ihφ
    have hback' : BackedBelow raw o w := hback.trans hancφ
    rcases henv with hB | ⟨-, f, hB, -⟩
    · exfalso
      apply hpresW _ _ w hback' _ (center_mem_cells w)
      apply hvacB
      rw [hB, ← hb]
      exact Blocks.blockIndex_cellOf _ _ _
    · have hrepb := hrep _ _ w hback'
      refine ⟨b, (Configuration.mem_support _ _).mpr (by rw [hrepb]; exact Option.some_ne_none _),
        ?_⟩
      rw [hB, hb]
      exact Or.inr (adjacent_vec _ f).symm

end

end Tile.Construction.Transport.FirstOpening



end

-- source: Tile.Construction.Invariant.CleanRoot
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.CleanRoot

open Tile.ATAM Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

/-- **The residuals of the field, discharged.** -/
theorem cleanRootTwoResiduals :
    Tile.Construction.Invariant.CleanRootReduced.CleanRootTwoResiduals :=
  fun _certificate _valid _ _ _ _ _ _ _ code hcode _h1 hseed hbirth =>
    ⟨⟨Tile.Construction.Passes.Out.OutgoingEnvelope.outgoingFromDispatch⟩,
      Tile.Construction.Transport.SenderPrime.rootsCanonical (chainFacts code hcode hseed),
      Tile.Construction.Transport.FirstOpening.firstOpeningSponsor (chainFacts code hcode hseed)
          hbirth⟩

/-- **`I2Open.finite_clean_and_root_ownership`**, exact type, no premise. -/
theorem finite_clean_and_root_ownership_proof :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed :=
  Tile.Construction.Invariant.CleanRootReduced.finite_clean_and_root_ownership_of_two
      cleanRootTwoResiduals

end Tile.Construction.Invariant.CleanRoot



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Invariant in
open Tile.Construction.Invariant.CleanRoot in
open Tile.ATAM in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Passes.Cbp.Adm0 in
theorem solution :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed :=
  @Tile.Construction.Invariant.CleanRoot.finite_clean_and_root_ownership_proof
end
