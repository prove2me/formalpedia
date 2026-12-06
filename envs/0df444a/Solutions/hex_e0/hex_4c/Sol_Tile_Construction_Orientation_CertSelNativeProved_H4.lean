-- Prove2me | solution 1 for Tile.Construction.Orientation.CertSelNativeProved.H4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:26:15.251194+00:00
-- url     : https://prove2.me/submissions/47889211-9f93-4870-970d-5d932cf30086

import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Definitions.hex_75.hex_7c.Def_Tile_Construction_Labels_LabelOwnershipR1PrefixEvenStitch
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
import Theorems.hex_bf.hex_ce.Thm_Tile_Construction_Select_StaticProved_h0
import Theorems.hex_ee.hex_c2.Thm_Tile_Construction_Labels_BFNamespaceCensus_z10b_faceB
import Theorems.hex_16.hex_e6.Thm_Tile_Construction_Labels_BFNamespaceCensus_q6e_noBF
import Theorems.hex_6f.hex_6a.Thm_Tile_Construction_Labels_BFNamespaceCensus_f_faceB
import Theorems.hex_ee.hex_90.Thm_Tile_Construction_Family_CodebookPremisesProved_q6eCodebookBF
import Theorems.hex_6e.hex_f7.Thm_Tile_Construction_Orientation_CertSelNativeProved_checked_tail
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

-- source: Tile.Construction.Labels.ProbeTailStringReplacePrefix
section

set_option autoImplicit false

open String String.Slice.Pattern String.Slice.Pattern.Model

namespace Tile.Construction.Labels.ProbeTailStringReplacePrefix

theorem slice_concat (s : String.Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
        (s.slice a c (String.Slice.Pos.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, String.Slice.toByteArray_copy_slice]
  symm
  apply ByteArray.extract_eq_extract_append_extract
  · exact hab
  · exact hbc

/-- Induct along the valid search partition: no match begins before the chosen
boundary, so all bytes before that boundary are copied unchanged. -/
theorem steps_prefix (s : String.Slice) (pat r : String) (pos : s.Pos)
    (xs : List (SearchStep s)) (hv : IsValidSearchFrom pat pos xs)
    (bound : s.Pos) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, renderSteps s r xs = (s.slice pos bound hb).copy ++ tail := by
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [renderSteps]⟩
  | @matched xs a b hm hv ih =>
    have he : a = bound := by
      by_contra h
      exact hn a (by grind) (by grind) hm.matchesAt
    subst bound
    exact ⟨renderSteps s r (.matched a b :: xs), by simp [String.Slice.copy_slice_self]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : bound ≤ b
    · refine ⟨(s.slice bound b hbb).copy ++ renderSteps s r xs, ?_⟩
      change (s.slice! a b).copy ++ renderSteps s r xs = _
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      rw [← String.append_assoc, slice_concat s a bound b hb hbb]
    · have hbb : b ≤ bound := by grind
      obtain ⟨tail, ht⟩ := ih hbb (fun q hq hqb => hn q (by grind) hqb)
      refine ⟨tail, ?_⟩
      change (s.slice! a b).copy ++ renderSteps s r xs = _
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      rw [ht, ← String.append_assoc, slice_concat]

theorem fold_render (s : Slice) (r : String) (xs : List (SearchStep s)) (acc : String) :
    xs.foldl (fun a x => a ++ renderStep s r x) acc = acc ++ renderSteps s r xs := by
  induction xs generalizing acc with
  | nil => simp [renderSteps]
  | cons x xs ih => simp [List.foldl_cons, ih, renderSteps, String.append_assoc]

/-- The library replacement fold equals concatenation of rendered search steps. -/
theorem replace_render (s : Slice) (pat r : String) :
    s.replace pat r = renderSteps s r (ToForwardSearcher.toSearcher pat s).toList := by
  unfold Slice.replace
  trans (ToForwardSearcher.toSearcher pat s).fold
    (fun a x => a ++ renderStep s r x) ""
  · congr 1
    funext a x
    cases x <;> simp [renderStep, String.appendSlice_eq, ToSlice.toSlice]
  · rw [← Std.Iter.foldl_toList, fold_render]
    simp

/-- Transfer the search-model invariant to the actual replacement operation. -/
theorem replace_prefix_of_no_match (s : Slice) (pat r : String) (hp : pat ≠ "")
    (bound : s.Pos)
    (hn : ∀ q, q < bound → ¬ MatchesAt pat q) :
    ∃ tail, s.replace pat r = (s.sliceTo bound).copy ++ tail := by
  obtain ⟨tail, ht⟩ := steps_prefix s pat r s.startPos _
    ((ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList s) bound
    (Slice.Pos.startPos_le _) (fun q _ hq => hn q hq)
  refine ⟨tail, ?_⟩
  rw [replace_render, ht, Slice.slice_startPos]

/-- Replacing a nonempty needle preserves a prefix when the needle's first
byte does not occur in that prefix.  This public form is shared by the LFT
copy proof and the RET side-label transport. -/
theorem replace_prefix_of_first_byte (p tail pat r : String)
    (hp : 0 < pat.toByteArray.size)
    (hn : ∀ i (hi : i < p.toByteArray.size), p.toByteArray[i] ≠ pat.toByteArray[0]) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  have hpat : pat ≠ "" := by
    intro he
    subst pat
    contradiction
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, q < bound → ¬ MatchesAt pat q := by
    intro q hq hm
    have hqi : q.offset.byteIdx < p.toByteArray.size := hq
    obtain ⟨hs, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    have hzero := hb 0 hp
    simp only [Nat.add_zero] at hzero
    simp only [he, String.toByteArray_append] at hzero
    rw [ByteArray.getElem_append_left hqi] at hzero
    exact hn _ hqi hzero.symm
  obtain ⟨rest, hrest⟩ := replace_prefix_of_no_match s pat r hpat bound hno
  refine ⟨rest, ?_⟩
  change s.replace pat r = p ++ rest
  rw [hrest, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Tile.Construction.Labels.ProbeTailStringReplacePrefix



end

-- source: Tile.Checker.Q6LabelDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.Q6LabelDescriptor

/-- Prefix separation survives arbitrary text after the fixed head. -/
theorem separated_append {q h : List Char}
    (hq : ¬ q <+: h ∧ ¬ h <+: q) (tail : List Char) :
    ¬ q <+: h ++ tail ∧ ¬ h ++ tail <+: q := by
  constructor
  · intro hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append h tail) with h1 | h2
    · exact hq.1 h1
    · exact hq.2 h2
  · intro hp
    exact hq.2 ((List.prefix_append h tail).trans hp)

end Tile.Checker.Q6LabelDescriptor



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

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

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

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Labels.CDprime
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank serial faces come from one of the two specified pairs. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Classify both serial endpoints or an internal edge by the independent grammar. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | c i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | cont i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | fork =>
    simp only [sourceFaces] at h
    split_ifs at h with h₁ h₂ h₃ <;>
      simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]
  | stop =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PortFace]

end Tile.Construction.Labels.CDprime



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem family_gen_zero (F : Tile.Construction.Family.Family String) (i : F.Index) :
    (family (0 : Fin 4) F).gen i = F.gen i := by
  simp [family, Tile.Construction.Family.Family.map]

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- One exact serializer boundary preserves the installed list, including its
order. Receiver reasoning below this boundary uses only typed constructors. -/
theorem keys_eq : keys = Tile.Construction.Family.FamiliesSmall.legKeys := by decide +kernel

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Labels.CDprimeSourceSpell
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeSourceSpell

open Tile.ATAM Tile.Geometry

open Tile.Construction.Labels.CDprime

/-- A source face satisfies the independent direction/port grammar after
rendering. The proof eliminates a single optional face, not a stock. -/
theorem stringFamily_faceLabelsIn : stringFamily.FaceLabelsIn baseAllows := by
  intro r d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, sourceFaces_portFace r d p hp, hs⟩

end Tile.Construction.Labels.CDprimeSourceSpell



end

-- source: Tile.Construction.Family.OriginE
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OriginEProbeData

theorem probeRace_eq (j : Fin 4) : probeRace j = taggedFamily.map (rotate j) := by
  unfold probeRace
  rfl

theorem retCd_eq (j : Fin 4) : retCd j =
    (Tile.Construction.Family.OriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map
        (rotate j) := by
  unfold retCd
  rfl

end Tile.Construction.Family.OriginE



end

-- source: Tile.Construction.Frames.FrozenBgate
section

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenBgate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp zp)

theorem stock_family (j : Fin 4) :
    (family j).stock = {frameKey j} := by
  rw [family, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Family.Family.stock_ofList]
  simp [frameKey]

end Tile.Construction.Frames.FrozenBgate



end

-- source: Tile.Construction.Race.Race55SourcePorts
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55Source

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem a_distinct (k : Fin 55) : aIn k ≠ aOut k := by
  unfold aIn aOut
  split <;> split <;> simp_all [xm, xp, ym, yp]
  all_goals split <;> simp_all [xm, xp, ym, yp]

theorem s_distinct (k : Fin 92) : sIn k ≠ sOut k := by
  unfold sIn sOut
  split <;> split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]

theorem a_distinct_rev (k : Fin 55) : aOut k ≠ aIn k := Ne.symm (a_distinct k)

theorem s_distinct_rev (k : Fin 92) : sOut k ≠ sIn k := Ne.symm (s_distinct k)

theorem serial_some (di do_ : Direction 3) (li lo g : BaseLabel)
    (d : Direction 3) (h : di ≠ do_) :
    serial di do_ li lo d = some g ↔ (d = di ∧ g = li) ∨ (d = do_ ∧ g = lo) := by
  by_cases hi : d = di
  · subst d; simp [serial, h, eq_comm]
  · simp [serial, hi, eq_comm]

/-- Exact equivalence, including absence of invented exposed ports. The proof
splits geometric bends rather than enumerating route positions. -/
theorem nativeTile_some_iff (r : Role) (d : Direction 3) (g : BaseLabel) :
    nativeTile r d = some g ↔ Port r d g := by
  constructor
  · intro h
    cases r with
    | fork p =>
      simp only [nativeTile] at h
      split at h
      · obtain rfl := Option.some.inj h; subst d; exact .forkGuide p
      · split at h
        · obtain rfl := Option.some.inj h; subst d; exact .forkReset p
        · split at h
          · obtain rfl := Option.some.inj h; subst d; exact .forkLaunch p
          · contradiction
    | apex p k =>
      rcases (serial_some _ _ _ _ _ _ (a_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .apexIn p k
      · exact .apexOut p k
    | start k =>
      rcases (serial_some _ _ _ _ _ _ (s_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .startIn k
      · exact .startOut k
    | claim =>
      rcases (serial_some _ _ _ _ _ _ (by simp [ym,zp])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .claimIn
      · exact .claimOut
    | ain0 =>
      rcases (serial_some _ _ _ _ _ _ (by simp [xp,xm])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .ainIn
      · exact .ainOut
  · intro h
    cases h <;> simp [nativeTile, serial, a_distinct_rev, s_distinct_rev, xm, xp, ym, yp, zp]

theorem typed_faces : typedFamily.FaceLabelsIn TypedAllows := by
  intro i d g h
  change (nativeTile i.2 ((rot i.1).symm d)).map (fun b => (i.1,b)) = some g at h
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i.2, (nativeTile_some_iff _ _ _).mp hb⟩

theorem string_faces : stringFamily.FaceLabelsIn allows0 := by
  intro i d s h
  change (typedFamily.gen i d).map spell = some s at h
  obtain ⟨g,hg,hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g,typed_faces i d g hg,hs⟩

/-- All outer frames retain the same source-role witness and append one suffix. -/
theorem framed_faces (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j stringFamily).FaceLabelsIn (allows j) := by
  intro i d s h
  change (stringFamily.gen i ((rot j).symm d)).map (Tile.Construction.Frames.Frozen.label j) =
      some s at h
  obtain ⟨s0,hs0,hs⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g,hg,rfl⟩ := string_faces i _ s0 hs0
  exact ⟨g,hg,hs⟩

/-- The unframed installed leaf satisfies the frame-zero grammar. -/
theorem string_faces_zero : stringFamily.FaceLabelsIn (allows 0) := by
  intro i d s h
  apply framed_faces 0 i d s
  simpa only [Tile.Construction.Frames.Frozen.family_gen_zero] using h

end Tile.Construction.Race.Race55Source



end

-- source: Tile.Construction.Frames.FrozenBgateSides
section

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenBgateSides

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp zp)

theorem key_other (side outer : Fin 4) (d : Direction 3)
    (hd : d ≠ inputDir side outer) :
    key side outer d = Tile.Construction.Frames.FrozenBgate.frameKey (totalFrame side outer) d := by
  simp [key,hd]

theorem stock_family (side outer : Fin 4) :
    (family side outer).stock = {key side outer} := by
  simp [family,Tile.Construction.Family.Family.stock_ofList]

end Tile.Construction.Frames.FrozenBgateSides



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

/-- Kept prefix of a search (the kept-prefix part of the `Tile.Construction.Return.RetReplacePrefix`
argument). -/
theorem keep_from (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [output]⟩
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    exact ⟨r ++ output r xs, by simp [output, chunk]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨tail, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨tail, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      refine ⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab),
        ← String.append_assoc, slice_concat]

/-- A search with no match in `[pos, bound)` and a match `[bound, finish)` renders the slice
`[pos, bound)`, then the replacement, then the rendering of a valid search from `finish`. -/
theorem output_hit (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound finish : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q)
    (hm : IsLongestMatchAt pat bound finish) :
    ∃ ys, IsValidSearchFrom pat finish ys ∧
      output r xs = (s.slice pos bound hb).copy ++ (r ++ output r ys) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact False.elim ((Std.not_lt_of_ge finish.le_endPos) hm.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    have hbf : b = finish := hab.eq hm
    subst hbf
    refine ⟨xs, hv, ?_⟩
    simp [output, chunk]
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨ys, hys, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨ys, hys, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      exact False.elim (hnom bound hb hlt hm.matchesAt)

/-- **Hit, then prefix kept.** No match starts in `A`; `pat` follows; no match starts in `Q`.
The rendering is `A`, the replacement, then `Q` and an unknown remainder. -/
theorem replace_hit_keep (A pat Q T r : String) (hpat : pat ≠ "")
    (hA : NoStartIn A pat) (hQ : NoStartIn Q pat) :
    ∃ T', (A ++ (pat ++ (Q ++ T))).replace pat r = A ++ (r ++ (Q ++ T')) := by
  let s := (A ++ (pat ++ (Q ++ T))).toSlice
  have he : s.copy = A ++ (pat ++ (Q ++ T)) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ (Q ++ T) := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have he'' : s.copy = ((A ++ pat) ++ Q) ++ T := he'.trans (String.append_assoc ..).symm
  let bound2 := Slice.Pos.ofEqAppend he''
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hfb : finish ≤ bound2 := by
    change (A ++ pat).utf8ByteSize ≤ (A ++ pat ++ Q).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = ((A ++ pat) ++ Q).toByteArray ++ T.toByteArray := by
    rw [he'', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < bound2 → ¬ MatchesAt pat q := by
    intro q hq hq2
    have hlo : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hhi : q.offset.byteIdx < (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ pat ++ Q).utf8ByteSize := hq2
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s Q _ hQ _ q hlo hhi
    intro i hi
    have hsz : ((A ++ pat) ++ Q).toByteArray.size =
        (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      simp [String.toByteArray_append, ByteArray.size_append]
    rw [key1, getElem?_pos (((A ++ pat) ++ Q).toByteArray ++ T.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos Q.toByteArray i hi, ByteArray.getElem_append_left (by omega)]
    simp only [String.toByteArray_append]
    rw [ByteArray.getElem_append_right (by simp)]
    congr 2
    simp
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨ys, hys, hout⟩ := output_hit pat r hpat s s.startPos bound finish _ hv
    (Slice.Pos.startPos_le _) hno1 hm
  obtain ⟨T', hT'⟩ := keep_from pat r hpat s finish bound2 ys hys hfb hno2
  refine ⟨T', ?_⟩
  have hQ' : (s.slice finish bound2 hfb).copy = Q := by
    have hh := slice_concat s s.startPos finish bound2 (Slice.Pos.startPos_le _) hfb
    rw [Slice.slice_startPos, Slice.slice_startPos,
      (Slice.Pos.splits_ofEqAppend he'').copy_sliceTo_eq,
      (Slice.Pos.splits_ofEqAppend he').copy_sliceTo_eq] at hh
    exact (String.append_right_inj (A ++ pat)).mp hh
  rw [replace_of_certificate _ pat r hpat _ hv, hout, hT', hQ', Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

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

/-- A pattern chunk. -/
theorem chunk_pat (pat : String) : Chunk pat pat := Or.inl rfl

end Tile.Construction.Labels.ReplaceChunks



end

-- source: Tile.Construction.Return.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Return.DescriptorFacts

open Tile.Construction.Return.Source

/-- A separating fixed prefix remains separating after arbitrary payload. -/
theorem sep_append {s : String} (h : Sep s) (body : String) : Sep (s ++ body) := by
  have hs := Tile.Checker.Q6LabelDescriptor.separated_append
    (q := ("c43-r1-BF" : String).toList) (h := s.toList) ⟨h.2, h.1⟩ body.toList
  exact ⟨by simpa only [String.toList_append] using hs.2,
    by simpa only [String.toList_append] using hs.1⟩

/-- Native RET spellings are disjoint from BF by their fixed constructor head. -/
theorem spell_sep (label : SourceLabel) : Sep label.spell := by
  cases label with
  | prbClimb => decide
  | seedLink => decide
  | centre => decide
  | retWire body =>
      exact sep_append (s := "c43-r1-RET:") (by decide) ("ret[" ++ (body ++ "]"))

/-- Removing the RET driver prefix keeps a separating `c43-r1-ret[` head,
even when the unknown wire body contains more replacement matches. -/
theorem stripped_wire_sep (body : String) :
    Sep (Tile.Construction.Return.SourceDecomposition.stripDriver
        (SourceLabel.retWire body).spell) := by
  have hne : (SourceLabel.retWire body).spell ≠ "c43-r1-PRB:win-climb[in]" := by
    intro he
    have hp : ("c43-r1-RET:" : String).toList <+:
        (SourceLabel.retWire body).spell.toList := by
      change ("c43-r1-RET:" : String).toList <+:
        ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).toList
      rw [String.toList_append]
      exact List.prefix_append _ _
    rw [he] at hp
    exact (by decide : ¬ ("c43-r1-RET:" : String).toList <+:
      ("c43-r1-PRB:win-climb[in]" : String).toList) hp
  obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
    "" "c43-r1-RET:" "ret[" (body ++ "]") "c43-r1-"
    (by decide) (by decide) (by decide)
  simp only [String.empty_append] at ht
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg hne]
  change Sep (("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).replace
    "c43-r1-RET:" "c43-r1-")
  rw [ht]
  simpa only [String.append_assoc] using
    sep_append (s := "c43-r1-" ++ "ret[") (by decide) tail

/-- The original repaired-spelling predicate holds for every descriptor. -/
theorem stripped_sep (label : SourceLabel) :
    Sep (Tile.Construction.Return.SourceDecomposition.stripDriver label.spell) := by
  cases label with
  | prbClimb => decide
  | seedLink =>
      obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
        "" "c43-r1-RET:" "seed-link" "" "c43-r1-"
        (by decide) (by decide) (by decide)
      simp only [String.empty_append] at ht
      change Sep (("c43-r1-RET:" ++ ("seed-link" ++ "")).replace "c43-r1-RET:" "c43-r1-")
      rw [ht]
      simpa only [String.append_assoc] using
        sep_append (s := "c43-r1-" ++ "seed-link") (by decide) tail
  | centre =>
      obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
        "" "c43-r1-RET:" "R5-centre-port[]" "" "c43-r1-"
        (by decide) (by decide) (by decide)
      simp only [String.empty_append] at ht
      change Sep (("c43-r1-RET:" ++ ("R5-centre-port[]" ++ "")).replace "c43-r1-RET:" "c43-r1-")
      rw [ht]
      simpa only [String.append_assoc] using
        sep_append (s := "c43-r1-" ++ "R5-centre-port[]") (by decide) tail
  | retWire body => exact stripped_wire_sep body

/-- The complete old RET dictionary premise, with no finite dictionary scan. -/
theorem retCodebookBF :
    ∀ k : Fin 290, Sep (Tile.Construction.Return.RoleData.labelName k) ∧
      Sep (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)) := by
  intro k
  exact ⟨spell_sep (Tile.Construction.Return.RoleData.decode k),
      stripped_sep (Tile.Construction.Return.RoleData.decode k)⟩

end Tile.Construction.Return.DescriptorFacts



end

-- source: Tile.Construction.Return.LabelShape
section

set_option autoImplicit false

namespace Tile.Construction.Return.LabelShape

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

/-- `NoStartIn` is closed under concatenation: each mismatch witness stays inside its part. -/
theorem noStart_append {p q pat : String} (hp : NoStartIn p pat)
    (hq : NoStartIn q pat) : NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hik, hne⟩ := hq (i - p.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simpa only [he] using hne

theorem RetPiece.append {p q : String} (hp : RetPiece p) (hq : RetPiece q) :
    RetPiece (p ++ q) := by
  refine ⟨noStart_append hp.1 hq.1, NoByte.append hp.2.1 hq.2.1, ?_⟩
  rw [String.toList_append, List.mem_append, not_or]
  exact ⟨hp.2.2, hq.2.2⟩

theorem retPiece_empty : RetPiece "" := by
  refine ⟨fun q hq => ?_, fun i hi => ?_, by simp⟩
  · simp at hq
  · simp at hi

theorem retPiece_digits : ∀ ds : List Digit, RetPiece (digitsText ds)
  | [] => retPiece_empty
  | d :: ds => by
    refine RetPiece.append ?_ (retPiece_digits ds)
    unfold RetPiece
    cases d <;> decide +kernel

theorem retPiece_body (b : Body) : RetPiece b.spell := by
  cases b with
  | chain family digits =>
    refine RetPiece.append ?_ (RetPiece.append ?_ (retPiece_digits digits))
    · unfold RetPiece
      cases family <;> decide +kernel
    · unfold RetPiece; decide +kernel
  | port name =>
    unfold RetPiece
    cases name <;> decide +kernel

theorem retStem_size {p : String} (hp : RetStem p) : 0 < p.utf8ByteSize := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem retStem_piece {p : String} (hp : RetStem p) : RetPiece p := by
  unfold RetPiece
  rcases hp with rfl | rfl | rfl <;> decide +kernel

/-- **The shape of every return label**, from `Tile.Construction.Return.RoleData.decode`'s
grammar. -/
theorem labelName_shape (k : Fin 290) :
    (k.val = 0 ∧ Tile.Construction.Return.RoleData.labelName k = "c43-r1-PRB:win-climb[in]") ∨
      (k.val ≠ 0 ∧ ∃ p rest, Tile.Construction.Return.RoleData.labelName k = "c43-r1-RET:" ++
          (p ++ rest) ∧
        RetStem p ∧ RetPiece rest) := by
  have hclose : RetPiece "]" := by unfold RetPiece; decide +kernel
  unfold Tile.Construction.Return.RoleData.labelName Tile.Construction.Return.RoleData.decode
      Tile.Construction.Return.Source.decodeWith
  by_cases hc : k = Tile.Construction.Return.RoleData.centreIndex
  · rw [if_pos hc]
    have hk1 : k.val = 1 := by rw [hc]; rfl
    exact Or.inr ⟨by omega, "R5-centre-port[", "]", by decide +kernel,
      Or.inr (Or.inr rfl), hclose⟩
  · rw [if_neg hc]
    have hk1 : k.val ≠ 1 := fun h => hc (Fin.ext (by rw [h]; rfl))
    unfold Tile.Construction.Return.RoleData.decodeNonCentre
    by_cases h2 : k.val < 2
    · rw [if_pos h2]
      exact Or.inl ⟨by omega, rfl⟩
    · rw [if_neg h2]
      by_cases h289 : k.val < 289
      · rw [if_pos h289]
        exact Or.inr ⟨by omega, "ret[", (Tile.Construction.Return.BodyGrammar.bodyAt k.val).spell ++
            "]", rfl,
          Or.inl rfl, RetPiece.append (retPiece_body _) hclose⟩
      · rw [if_neg h289]
        exact Or.inr ⟨by omega, "seed-link", "", by decide +kernel, Or.inr (Or.inl rfl),
          retPiece_empty⟩

theorem ret_take8 (tail : String) :
    ("c43-r1-RET:" ++ tail).toList.take 8 = ("c43-r1-RET:" : String).toList.take 8 := by
  rw [String.toList_append, List.take_append,
    show 8 - ("c43-r1-RET:" : String).toList.length = 0 by decide +kernel,
    List.take_zero, List.append_nil]

theorem ret_ne_prb (tail : String) : "c43-r1-RET:" ++ tail ≠ "c43-r1-PRB:win-climb[in]" := by
  intro he
  have hh := congrArg (fun s : String => s.toList.take 8) he
  simp only [ret_take8] at hh
  exact (by decide +kernel : ("c43-r1-RET:" : String).toList.take 8 ≠
    ("c43-r1-PRB:win-climb[in]" : String).toList.take 8) hh

/-- `stripDriver` on a tagged label: the one leading tag becomes `c43-r1-`, and the text after
it is kept, since no further tag can start in it
(`Tile.Construction.Labels.ReplaceChunks.replace_chunks`). -/
theorem stripDriver_ret (t : String) (ht : NoStartIn t "c43-r1-RET:") (ht0 : 0 < t.utf8ByteSize) :
    Tile.Construction.Return.SourceDecomposition.stripDriver ("c43-r1-RET:" ++ t) = "c43-r1-" ++
        t := by
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg (ret_ne_prb t)]
  have hpat : ("c43-r1-RET:" : String) ≠ "" := by decide +kernel
  have htne : t ≠ "c43-r1-RET:" := by
    rintro rfl
    obtain ⟨k, hk, -, hne⟩ := ht 0 (by decide +kernel)
    exact hne (by rw [Nat.zero_add])
  have hcat : "c43-r1-RET:" ++ t =
      Tile.Construction.Labels.ReplaceChunks.concat ["c43-r1-RET:", t] := by
    simp [Tile.Construction.Labels.ReplaceChunks.concat]
  rw [hcat, Tile.Construction.Labels.ReplaceChunks.replace_chunks _ _ hpat]
  · simp [Tile.Construction.Labels.ReplaceChunks.render,
      Tile.Construction.Labels.ReplaceChunks.concat, htne]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Tile.Construction.Labels.ReplaceChunks.chunk_pat _
    · exact Or.inr ⟨ht0, ht⟩

/-- The stripped spelling: the PRB substitute, or `c43-r1-`, a stem and a remainder. -/
theorem stripDriver_shape (k : Fin 290) :
    (k.val = 0 ∧ Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
        "c43-r1-win-climb[in]") ∨
      (k.val ≠ 0 ∧ ∃ p rest, Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) =
        ("c43-r1-" ++ p) ++ rest ∧ RetStem p ∧ RetPiece rest) := by
  rcases labelName_shape k with ⟨h0, hl⟩ | ⟨h0, p, rest, hl, hs, hr⟩
  · left
    refine ⟨h0, ?_⟩
    rw [hl]
    simp [Tile.Construction.Return.SourceDecomposition.stripDriver]
  · right
    refine ⟨h0, p, rest, ?_, hs, hr⟩
    rw [hl, stripDriver_ret _ (noStart_append (retStem_piece hs).1 hr.1)
      (by rw [String.utf8ByteSize_append]; have := retStem_size hs; omega),
      String.append_assoc]

/-- No byte of a stripped label is `#`. -/
theorem stripDriver_noHash (k : Fin 290) :
    NoByte 35 (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)) := by
  rcases stripDriver_shape k with ⟨-, he⟩ | ⟨-, p, rest, he, hs, hr⟩ <;> rw [he]
  · decide +kernel
  · exact NoByte.append (NoByte.append (by decide +kernel) (retStem_piece hs).2.1) hr.2.1

section Injective

open Tile.Construction.Return.BodyGrammar

open Tile.Construction.Labels.SourceSpell (ChainFamily)

end Injective

end Tile.Construction.Return.LabelShape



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

theorem withTable_extras : (D.withTable kt ot).extras = D.extras := rfl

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

-- source: Tile.Construction.Prefix.Decrement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Decrement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

/-- The direct-even repair and odd reader both retain the raw HEAD interfaces. -/
theorem reader_eq_raw (p b : Bool) : reader p b = rawTile p .head b .lu := by
  funext e
  cases p <;> simp [reader, Tile.Construction.Prefix.EvenStation.reader, readerTile,
    Tile.Construction.Prefix.Transition.hasTail]

/-- A landing reader emits only its source input and output ports. -/
theorem sound : family.FaceLabelsIn allows := by
  intro i e l h
  change (reader (parity i) false e).map labelSpell = some l at h
  rw [reader_eq_raw] at h
  simp only [rawTile] at h
  split_ifs at h with hz hx
  · exact ⟨parity i, Or.inr ⟨hz, (Option.some.inj h).symm⟩⟩
  · exact ⟨parity i, Or.inl ⟨hx, (Option.some.inj h).symm⟩⟩
  · cases h

/-- The even literal key is the restored direct-even HEAD reader. -/
theorem even_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[0] = family.gen (0 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- The odd literal key is the native odd HEAD reader. -/
theorem odd_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[1] = family.gen (1 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- Reindex each of the two installed keys by its semantic reader role.
This is a two-constructor unfolding, not a stock or codebook certificate. -/
theorem installed_reindex (i : Tile.Construction.Family.FamiliesSmall.q6dFamily.Index) :
    ∃ r : Fin 2, Tile.Construction.Family.FamiliesSmall.q6dFamily.gen i = family.gen r := by
  have hi := i.property
  change i.val ∈ Tile.Construction.Family.FamiliesSmall.q6dKeys.toFinset at hi
  simp only [List.mem_toFinset, Tile.Construction.Family.FamiliesSmall.q6dKeys, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi
  · exact ⟨0, hi.trans even_key⟩
  · exact ⟨1, hi.trans odd_key⟩

/-- The installed base inherits its contract from the semantic reader family. -/
theorem installed_sound : Tile.Construction.Family.FamiliesSmall.q6dFamily.FaceLabelsIn allows := by
  intro i e l h
  obtain ⟨r, hr⟩ := installed_reindex i
  rw [hr] at h
  exact sound r e l h

end Tile.Construction.Prefix.Decrement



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

theorem BF1e.extras_eq : BF1e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF1e.data_eq).trans (Data.withTable_extras _ _ _)

theorem BF2e.extras_eq : BF2e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF2e.data_eq).trans (Data.withTable_extras _ _ _)

theorem BF3e.extras_eq : BF3e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF3e.data_eq).trans (Data.withTable_extras _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Select.SkipRows
section

set_option autoImplicit false

namespace Tile.Construction.Select.SkipRows

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.SiteIndex

section Strings

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem getElem_of_eq {A B : ByteArray} (h : A = B) (i : ℕ) (hi : i < A.size) :
    A[i] = B[i]'(h ▸ hi) := by
  subst h
  rfl

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Replacing a pattern one of whose bytes is absent from `x` leaves `x` unchanged. -/
theorem replace_of_noByte (x pat r : String) (hpat : pat ≠ "") (hx0 : 0 < x.utf8ByteSize)
    (k : ℕ) (hk : k < pat.toByteArray.size) (b : UInt8) (hb : pat.toByteArray[k] = b)
    (hx : NoByte b x) : x.replace pat r = x := by
  have hlt : x.toSlice.startPos < x.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hx0
  have valid : IsValidSearchFrom pat x.toSlice.startPos
      [.rejected x.toSlice.startPos x.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ _ hmatch
      obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
      have hz := hbytes k hk
      have key : x.toSlice.copy.toByteArray = x.toByteArray := by rw [String.copy_toSlice]
      have hq : q.offset.byteIdx + k < x.toSlice.copy.toByteArray.size := by omega
      exact hx _ _ ((getElem_of_eq key _ hq).symm.trans (hz.symm.trans hb))
    · exact .endPos
  rw [replace_of_certificate x pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- One literal substitution between symbolic pieces: if the first pattern byte is
absent from the nonempty prefix `p` and the nonempty suffix `tail`, the only match is
the displayed one. -/
theorem replace_one_of_noByte (p pat tail r : String) (hpat : pat ≠ "")
    (hp0 : 0 < p.utf8ByteSize) (ht0 : 0 < tail.utf8ByteSize)
    (h0 : 0 < pat.toByteArray.size) (b : UInt8) (hb : pat.toByteArray[0] = b)
    (hp : NoByte b p) (ht : NoByte b tail) :
    (p ++ (pat ++ tail)).replace pat r = p ++ r ++ tail := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change p.utf8ByteSize ≤ (p ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < p.utf8ByteSize
    exact hp0
  have hpost : finish < s.endPos := by
    change (p ++ pat).utf8ByteSize < (p ++ (pat ++ tail)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (p ++ pat).toByteArray ++ tail.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmatch
    have hqi : q.offset.byteIdx < p.toByteArray.size := hq
    obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
    have hz := hbytes 0 h0
    have hq' : q.offset.byteIdx + 0 < s.copy.toByteArray.size := by omega
    have hz' := hz.trans (getElem_of_eq key0 _ hq')
    rw [ByteArray.getElem_append_left (by simpa using hqi)] at hz'
    exact hp _ _ (hz'.symm.trans hb)
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq _ hmatch
    have hqi : (p ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
    have hz := hbytes 0 h0
    have hq' : q.offset.byteIdx + 0 < s.copy.toByteArray.size := by omega
    have hz' := hz.trans (getElem_of_eq key1 _ hq')
    rw [ByteArray.getElem_append_right (by simpa using hqi)] at hz'
    exact ht _ _ (hz'.symm.trans hb)
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (p ++ (pat ++ tail)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq, String.append_assoc]

end Strings

section Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Native.CommonSelectSourceDecoder

end Spelling

end Tile.Construction.Select.SkipRows



end

-- source: Tile.Construction.Passes.Fan.OpenFaces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OpenFaces

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Driver

/-- The first LU tile can expose a shared source label only on its occupied
back face, and then only in the header state. -/
theorem first_lu_shared_only_back
    (p : Parity) (s : State) (b : Bool)
    (e : Direction 3) (g : Label)
    (hface : ((fanDriver p).first s b).2 e = some g)
    (hshared : SharedStationLabel g) :
    s = .header ∧ e = zm := by
  by_cases he : e = zm
  · subst e
    simp [fanDriver, readerTile, zm, xp] at hface
    subst g
    cases s <;> simp [SharedStationLabel] at hshared ⊢
  · by_cases hx : e = xp
    · subst e
      simp [fanDriver, readerTile, zm, xp] at hface
      subst g
      simp [SharedStationLabel] at hshared
    · simp [fanDriver, readerTile, he, hx] at hface

/-- Across all eight reader roles, the only shared-label occurrence is the
header LU's back face. -/
theorem reader_shared_only_header_lu
    (p : Parity) (s : State) (b : Bool)
    (r : Role) (e : Direction 3) (g : Label)
    (hface : readerTile p s b r e = some g)
    (hshared : SharedStationLabel g) :
    r = .lu ∧ s = .header ∧ e = zm := by
  cases r with
  | lu =>
      have hfirst : ((fanDriver p).first s b).2 e = some g := by
        cases b <;> simpa [fanDriver, readerTile] using hface
      have h := first_lu_shared_only_back p s b e g hfirst hshared
      exact ⟨rfl,h.1,h.2⟩
  | ln =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | pb =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | bl =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | en =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branch =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branchBack => simp [readerTile] at hface; split_ifs
                      at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branchLow => simp [readerTile] at hface; split_ifs
                  at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]

/-- The reader prefix has a unique shared-label occurrence: its first LU
move in the header state, queried from the back. -/
theorem readerPiece_shared_only_first
    (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ readerPiece p s b)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g)
    (hshared : SharedStationLabel g) :
    s = .header ∧ m = (fanDriver p).first s b ∧ e = zm := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hm
  have ht : readerTile p s b r e = some g := by
    rw [← congrArg Prod.snd hr] at hface
    exact hface
  obtain ⟨hrlu, hs, he⟩ := reader_shared_only_header_lu p s b r e g ht hshared
  subst r
  refine ⟨hs, ?_, he⟩
  rw [← hr]
  cases b <;> rfl

/-- The source FAN transition never returns to the header control state. -/
theorem nextState_ne_header (s : State) (b : Bool) :
    nextState s b ≠ .header := by
  cases s <;> cases b <;>
    simp [nextState, step] <;>
    split_ifs <;> simp_all

theorem guideTile_private
    (p : Parity) (s : State) (i : Fin 63)
    (e : Direction 3) (g : Label)
    (hface : guideTile p s i e = some g) : FanStationPrivate g := by
  intro hs
  simp [guideTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel]

theorem excursionTile_private
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (e : Direction 3) (g : Label)
    (hface : excursionTile p s b i e = some g) : FanStationPrivate g := by
  intro hs
  simp [excursionTile] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel]

theorem forkTile_private
    (p : Parity) (s : State) (b : Bool)
    (e : Direction 3) (g : Label)
    (hface : forkTile p s b e = some g) : FanStationPrivate g := by
  intro hs
  simp [forkTile] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel, nextState_ne_header]

theorem guidePiece_private
    (p : Parity) (s : State) (m : PhysicalMove 3 Label)
    (hm : m ∈ guidePiece p s)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g) : FanStationPrivate g := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have ht : guideTile p s i e = some g := by
    rw [← congrArg Prod.snd hi] at hface
    exact hface
  exact guideTile_private p s i e g ht

theorem excursionPiece_private
    (p : Parity) (s : State) (b : Bool) (m : PhysicalMove 3 Label)
    (hm : m ∈ excursionPiece p s b)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g) : FanStationPrivate g := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have ht : excursionTile p s b i e = some g := by
    rw [← congrArg Prod.snd hi] at hface
    exact hface
  exact excursionTile_private p s b i e g ht

theorem tile2_private (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : FanStationPrivate g₁) (h₂ : FanStationPrivate g₂) :
    PrivateTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hface
  simp [tile2] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    assumption

theorem startTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (startTile p s b) := by
  cases p <;> exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem startSecondTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (startSecondTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem bridgeStartTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (bridgeStartTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem northCornerTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (northCornerTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem northRunTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    PrivateTile (northRunTile p s b i) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem evenTerminal_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ evenTerminal p s b, PrivateTile m.2 := by
  intro m hm
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals apply tile2_private <;> simp [FanStationPrivate, SharedStationLabel]

theorem oddTerminal_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ oddTerminal p s b, PrivateTile m.2 := by
  intro m hm
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply tile2_private <;> simp [FanStationPrivate, SharedStationLabel]

theorem rawStorePiece_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ rawStorePiece p s b, PrivateTile m.2 := by
  cases p
  · simp [rawStorePiece, startTile_private, bridgeStartTile_private,
      northCornerTile_private]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact northRunTile_private false s b i
    · exact evenTerminal_private false s b (a, t) h
  · simp [rawStorePiece, startTile_private, startSecondTile_private,
      bridgeStartTile_private, northCornerTile_private]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact northRunTile_private true s b i
    · exact oddTerminal_private true s b (a, t) h

theorem storeBridge_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (storeBridge p s b).2 := by
  exact tile2_private _ _ _ _
    (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem changedStoreTile_private (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : PrivateTile t) : PrivateTile (changedStoreTile p s b q t) := by
  intro e g hface
  simp only [changedStoreTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact ht e g hface

theorem nativeStorePiece_private (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeStorePiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g := by
  simp only [nativeStorePiece] at hm
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hm
  have ht : PrivateTile t := rawStorePiece_private p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact storeBridge_private p s b e g hface
    · have hf : changedStoreTile p s b q t e = some g := by
        simpa only [hbridge] using hface
      exact changedStoreTile_private p s b q t ht e g hf
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact changedStoreTile_private p s b q t ht e g hface

theorem returnTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    PrivateTile (returnTile p s b i) := by
  intro e g hface
  simp [returnTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    simp_all [FanStationPrivate, SharedStationLabel]

theorem changedReturnTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    PrivateTile (changedReturnTile p s b i) := by
  intro e g hface
  simp only [changedReturnTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact returnTile_private p s b i e g hface

theorem returnBridge_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (returnBridge p s b).2 := by
  exact tile2_private _ _ _ _
    (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem nativeReturnPath_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ nativeReturnPath p s b, PrivateTile m.2 := by
  intro m hm
  simp only [nativeReturnPath] at hm
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hm
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact changedReturnTile_private p s b i
    · exact returnBridge_private p s b
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact changedReturnTile_private p s b i

theorem next_lo_private (p : Parity) (s : State) (b : Bool)
    (level : Nat) :
    FanStationPrivate (.north (.lo p (nextState s b) level)) := by
  intro hs
  have hn := nextState_ne_header s b
  cases hq : nextState s b <;>
    simp [SharedStationLabel, hq] at hs <;>
    exact hn hq

theorem evenLoTail_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ evenLoTail p s b, PrivateTile m.2 := by
  intro m hm
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  all_goals exact tile2_private _ _ _ _ (next_lo_private p s b _) (next_lo_private p s b _)

theorem oddLoTail_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ oddLoTail p s b, PrivateTile m.2 := by
  intro m hm
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  exact tile2_private _ _ _ _
    (next_lo_private p s b _) (next_lo_private p s b _)

theorem changedLoTile_private (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : PrivateTile t) : PrivateTile (changedLoTile p s b q t) := by
  intro e g hface
  simp only [changedLoTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact ht e g hface

theorem nativeReturnPiece_private (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeReturnPiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g := by
  simp only [nativeReturnPiece, List.mem_append] at hm
  rcases hm with hpath | htail
  · exact nativeReturnPath_private p s b m hpath e g hface
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : PrivateTile t := by
      cases p
      · exact evenLoTail_private false s b (q, t) (by simpa using hraw)
      · exact oddLoTail_private true s b (q, t) (by simpa using hraw)
    exact changedLoTile_private p s b q t ht e g hface

/-- Every nonblank source station face is FAN-private, except the header LU
back face carrying the shared FUP entry label. -/
theorem station_face_private_or_entry
    (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ stationPiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g ∨
      (s = .header ∧ m = (fanDriver p).first s b ∧ e = zm ∧
        g = .north (.lo p .header 3)) := by
  unfold stationPiece at hm
  rcases List.mem_append.mp hm with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · unfold nativeStationPiece at hnative
      rcases List.mem_append.mp hnative with hfront | hreturn
      · rcases List.mem_append.mp hfront with hfront | hexcursion
        · rcases List.mem_append.mp hfront with hreader | hstore
          · by_cases hp : FanStationPrivate g
            · exact Or.inl hp
            · have hs : SharedStationLabel g := not_not.mp hp
              obtain ⟨hstate, hfirst, hback⟩ :=
                readerPiece_shared_only_first p s b m hreader e g hface hs
              right
              refine ⟨hstate, hfirst, hback, ?_⟩
              rw [hfirst, hstate, hback] at hface
              simpa [fanDriver, readerTile, zm, xp] using hface.symm
          · exact Or.inl (nativeStorePiece_private p s b m hstore e g hface)
        · exact Or.inl (excursionPiece_private p s b m hexcursion e g hface)
      · exact Or.inl (nativeReturnPiece_private p s b m hreturn e g hface)
    · exact Or.inl (guidePiece_private p (nextState s b) m hguide e g hface)
  · have hm' : m = (pos 31 1 0, forkTile p s b) :=
      List.mem_singleton.mp hfork
    subst m
    exact Or.inl (forkTile_private p s b e g hface)

end Tile.Construction.Passes.Fan.OpenFaces



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Gates
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Gates

open Tile.ATAM Tile.Geometry

/-- Source-key faces contain only the RET input and the frame-selected BF wire. -/
theorem source_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey j e = some l) :
    l = "c43-r1-RET:ret[D,gate]" ∨ l = Tile.Construction.Frames.FrozenBgate.bfLaunch j := by
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey Tile.Construction.Family.FamiliesSmall.mk
      at h
  split_ifs at h <;> simp_all

/-- Physical rotation preserves the source grammar while adding its frame suffix. -/
theorem frameKey_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) : allows j e l := by
  change (Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  cases hs : Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    rcases source_sound j _ s hs with rfl | rfl
    · exact Or.inl hl.symm
    · exact Or.inr hl.symm

/-- Soundness for every frame of the source-shaped BGATE constructor. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgate.sourceKey j := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change Tile.Construction.Frames.Frozen.tile j i.val e = some l at h
  rw [hi] at h
  exact frameKey_sound j e l h

/-- The frame-zero catalog branch obeys the same two-production grammar. -/
theorem zero_sound : Tile.Construction.Family.FamiliesSmall.bgateFamily.FaceLabelsIn
    (allows 0) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.FamiliesSmall.bgateKey := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  have hs := source_sound 0 e l h
  simpa [allows] using hs

/-- All sixteen side/outer-frame gate instances share one source proof. -/
theorem side_sound (side outer : Fin 4) :
    (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
        (sideAllows side outer) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgateSides.key side outer := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  unfold Tile.Construction.Frames.FrozenBgateSides.key at h
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer
  · exact Or.inl ⟨he, (Option.some.inj (by simpa [he] using h)).symm⟩
  · exact Or.inr ⟨he, frameKey_sound _ e l (by simpa [he] using h)⟩

/-- The installed BGATE entry uses the literal source at zero and the framed
source elsewhere; both obey the same parameterized grammar. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)).FaceLabelsIn (allows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using zero_sound
  · rw [if_neg hj]
    exact sound j

/-- The installed side-gate entries are exactly the source-shaped constructors. -/
theorem installed_side_sound (side outer : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side outer)).FaceLabelsIn
      (sideAllows side outer) := by
  change (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
      (sideAllows side outer)
  exact side_sound side outer

end Tile.Construction.Labels.LabelOwnershipR1Gates



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement

open Tile.ATAM Tile.Geometry

/-- Transport a frame-zero grammar through the source's physical rotation and
label suffix. The source grammar is stated on generator faces, independently
of stock and fibres. -/
theorem framed_sound (F : Tile.Construction.Family.Family String)
    (P : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j F).FaceLabelsIn
      (fun e l => ∃ s,
        P ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            j.val)).symm e) s ∧
        l = Tile.Construction.Frames.Frozen.label j s) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (F.gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : F.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, hF i _ s hs, hl.symm⟩

/-- The installed landing pair inherits its grammar by reindexing the two
literal keys to the native odd and restored direct-even HEAD readers. -/
theorem q6dSource_sound : Tile.Construction.Family.FamiliesSmall.q6dFamily.FaceLabelsIn
    q6dSourceAllows := by
  exact Tile.Construction.Prefix.Decrement.installed_sound

/-- One proof covers the Q6D source and all of its physical frame images. -/
theorem q6d_sound (j : Fin 4) :
    (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
      else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j) := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    have h0 := framed_sound Tile.Construction.Family.FamiliesSmall.q6dFamily
      q6dSourceAllows q6dSource_sound (0 : Fin 4)
    intro i e l h
    apply h0 i e l
    simpa [Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simp only [hj, if_false]
    change
        (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.Family.FamiliesSmall.q6dFamily).FaceLabelsIn (q6dAllows j)
    intro i e l h
    exact framed_sound Tile.Construction.Family.FamiliesSmall.q6dFamily q6dSourceAllows
        q6dSource_sound j i e l h

/-- Exact registry target: every installed Q6D frame has the semantic
even/odd HEAD landing labels on the rotated source faces. -/
theorem q6d_installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)).FaceLabelsIn
        (q6dAllows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j)
  exact q6d_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch

open Tile.ATAM Tile.Geometry

/-- Each canonical physical splice index has a source role, so its occupied
faces satisfy the constructor grammar even after physical deduplication. -/
theorem source_sound :
    Tile.Construction.Prefix.Stitch.family.FaceLabelsIn sourceAllows := by
  intro i e l h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Stitch.recipe.gen_surjective i
  change Tile.Construction.Prefix.Stitch.recipe.gen i e = some l at h
  rw [← hr] at h
  cases r with
  | workingReset p k => exact Or.inl ⟨p, k, h⟩
  | resetFork b => exact Or.inr (Or.inl ⟨b, h⟩)
  | periodicReturn r => exact Or.inr (Or.inr (Or.inl ⟨r, h⟩))
  | capReentry => exact Or.inr (Or.inr (Or.inr h))

/-- All source-generated frame images satisfy the rotated constructor grammar. -/
theorem frame_sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Stitch.family.gen i) e =
      some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Prefix.Stitch.family.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, source_sound i _ s hs, hl.symm⟩

/-- The installed family uses the direct structural source at frame zero and
its physical frame images at frames one through three. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch j)).FaceLabelsIn
        (allows j) := by
  change (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
    else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    intro i e l h
    have h0 := frame_sound (0 : Fin 4) i e l
    apply h0
    simpa [Tile.Construction.Frames.FrozenFamilies.frame,
        Tile.Construction.Frames.FrozenFamilies.source,
      Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simpa [hj] using frame_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Seed
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Seed

open Tile.ATAM Tile.Geometry

/-- The normalized diagnostic generator has exactly the three source roles
admitted by `allows`. -/
theorem base_sound : Tile.Construction.Family.Seed.seedFamily.FaceLabelsIn allows := by
  intro i e l h
  unfold Tile.Construction.Family.Seed.seedFamily at i h
  change GlueLift.liftTile Tile.Construction.Family.Seed.normalize
      (Tile.Construction.Family.Seed.rawFamily.gen i) e = some l at h
  rcases i with ⟨parent, mask⟩ | ⟨parent, mask, tag⟩ | mask
  · exact Or.inl ⟨parent, mask, h⟩
  · exact Or.inr (Or.inl ⟨parent, mask, tag, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mask, h⟩))

/-- Each appended TDN root is generated by `rootAtLaunch`, and its face
labels satisfy the fourth source clause. -/
theorem tdn_sound : Tile.Construction.Family.SeedFrozenRoots.tdnRoots.FaceLabelsIn allows := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.SeedFrozenRoots.tdnRoot (0 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.tdnRoot (1 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.oddRoot (0 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.oddRoot (1 : Fin 2) := by
    have hm := i.property
    change i.val ∈ [Tile.Construction.Family.SeedFrozenRoots.tdnRoot (0 : Fin 2),
      Tile.Construction.Family.SeedFrozenRoots.tdnRoot (1 : Fin 2),
          Tile.Construction.Family.SeedFrozenRoots.oddRoot (0 : Fin 2),
      Tile.Construction.Family.SeedFrozenRoots.oddRoot (1 : Fin 2)].toFinset at hm
    simpa only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] using hm
  change i.val e = some l at h
  rcases hi with hi | hi | hi | hi
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by simpa [hi] using h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by simpa [hi] using h⟩)))

  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by simpa [hi] using h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by simpa [hi] using h⟩)))

/-- The installed inventory's SEED entry is the union of the structural
diagnostic family and the four structural TDN roots. -/
theorem installed_sound :
    (Tile.Construction.Labels.Inventory.r5Inventory.family .seed).FaceLabelsIn allows := by
  change Tile.Construction.Family.SeedFrozenRoots.seedFamily.FaceLabelsIn allows
  intro i e l h
  change (Tile.Construction.Family.Seed.seedFamily.union
      Tile.Construction.Family.SeedFrozenRoots.tdnRoots).gen i e = some l at h
  cases i with
  | inl i => exact base_sound i e l h
  | inr i => exact tdn_sound i e l h

end Tile.Construction.Labels.LabelOwnershipR1Seed



end

-- source: Tile.Construction.Labels.LabelOwnershipR1DRP
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1DRP

open Tile.ATAM Tile.Geometry

/-- Every generator of the D1 base family is a retained source role or its
single repaired head. This bridges the constructor sum to the source grammar. -/
theorem base_sound : Tile.Construction.Labels.DRPString.base.FaceLabelsIn sourceAllows := by
  intro i e s hs
  rcases i with ⟨r, hr⟩ | h
  · change Tile.Construction.Labels.DRPString.rawGen r e = some s at hs
    exact Or.inl ⟨r, hr, hs⟩
  · have hh : h.val = Tile.Construction.Labels.DRPString.repairedHead := by
      have hm := h.property
      change h.val ∈ ([Tile.Construction.Labels.DRPString.repairedHead] :
        List (Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String)).toFinset at hm
      simpa only [List.mem_toFinset, List.mem_singleton] using hm
    change h.val e = some s at hs
    exact Or.inr (hh ▸ hs)

/-- The source grammar remains sound after rotation and frame suffixing. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Labels.DRPString.frame j).FaceLabelsIn (allows j) := by
  intro i e l hl
  change (Tile.Construction.Labels.DRPString.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at hl
  cases he : Tile.Construction.Labels.DRPString.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [he] at hl
  | some s =>
    refine ⟨s, base_sound i _ s he, ?_⟩
    simpa [he] using hl

/-- The installed DRP entry is exactly the source-shaped D1 family in every
physical frame. This is the registry's DRP soundness component. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.drp j)).FaceLabelsIn (allows j) := by
  change (Tile.Construction.Labels.DRPString.frame j).FaceLabelsIn (allows j)
  exact sound j

end Tile.Construction.Labels.LabelOwnershipR1DRP



end

-- source: Tile.Construction.Labels.LabelOwnershipRace55
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipRace55

/-- Every occupied face in an installed RACE55 frame has an independent
source-role port witness, transported by that frame's rotation and spelling. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.race55 j)).FaceLabelsIn
      (Tile.Construction.Race.Race55Source.allows j) := by
  change (if j.val = 0 then Tile.Construction.Race.Race55Source.stringFamily
    else Tile.Construction.Frames.Frozen.family j
            Tile.Construction.Race.Race55Source.stringFamily).FaceLabelsIn
      (Tile.Construction.Race.Race55Source.allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using Tile.Construction.Race.Race55Source.string_faces_zero
  · simpa [hj] using Tile.Construction.Race.Race55Source.framed_faces j

end Tile.Construction.Labels.LabelOwnershipRace55



end

-- source: Tile.Construction.Passes.Delay.OriginBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.OriginBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.FrameExclusion

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling

/-- Classify the two source gate ports. The four branches below are exactly
the four physical frame clauses of gateTile; no stock rows are inspected. -/
theorem gate_face_classification (j : Fin 4) (e : Direction 3) (s : String)
    (hs : Tile.Construction.Family.OriginE.gateTile j e = some s) :
    s.toList.take 1 = ['W'] ∨ s = Tile.Construction.Family.OriginE.frameLabel j (gateHead j) := by
  fin_cases j <;>
    simp only [Tile.Construction.Family.OriginE.gateTile,Tile.Construction.Family.OriginE.mk]
        at hs <;>
    split_ifs at hs <;> cases hs <;>
    simp [gateHead,Tile.Construction.Family.OriginE.frameLabel,String.toList_append] <;> rfl

end Tile.Construction.Passes.Delay.OriginBoundary



end

-- source: Tile.Construction.Prefix.PrefixLo3ForeignStrings
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Prefix.Q6Lo3ForeignResidual

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Labels.Inventory

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

/-- If the initial search interval is a match, replacement begins with the
replacement text, regardless of subsequent matches. -/
theorem output_leading_prefix (pat replacement : String) (hp : pat ≠ "")
    (source : String.Slice) (pos q : source.Pos) (steps : List (SearchStep source))
    (hq : IsLongestMatchAt pat pos q) (hv : IsValidSearchFrom pat pos steps) :
    ∃ tail, output replacement steps = replacement ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  cases hv with
  | endPos => exact False.elim (Std.not_lt_of_ge q.le_endPos hq.lt)
  | @matched steps a b hm hv =>
    exact ⟨output replacement steps, by simp [output, chunk]⟩
  | mismatched hab hn hv =>
    exact False.elim (hn _ (Std.le_refl _) hab hq.matchesAt)

/-- Replacing a nonempty initial token preserves its replacement as a prefix. -/
theorem replace_initial_prefix (pat tail replacement : String) (hp : pat ≠ "") :
    ∃ rest, (pat ++ tail).replace pat replacement = replacement ++ rest := by
  let source := (pat ++ tail).toSlice
  have he : source.copy = pat ++ tail := String.copy_toSlice
  let q := String.Slice.Pos.ofEqAppend he
  have hq : IsLongestMatchAt pat source.startPos q := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
    have hc := congrArg String.toByteArray
      (String.Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq
    simpa only [← String.Slice.slice_startPos, String.Slice.toByteArray_copy_slice,
      String.Slice.offset_startPos, String.Pos.Raw.byteIdx_zero] using hc
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList source
  rw [replace_of_certificate (pat ++ tail) pat replacement hp _ hv]
  exact output_leading_prefix pat replacement hp source source.startPos q _ hq hv

end Tile.Construction.Prefix.Q6Lo3ForeignResidual



end

-- source: Tile.Construction.Seed.RootedNative
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Simulation

section Presenter

variable {SL : Type} [DecidableEq SL]

end Presenter

section Exposure

open Tile.Checker.FiniteSeed

open Tile.Construction.Seed.Columns (Entry dirOf dirIndex decodePort seedManifest cellPos colCell colTemplate gateCell)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile)

open Tile.Construction.Seed.MacroSeedCensus (pos lanePath laneX laneY trunk)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (centreRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates headFix tdnTemplates headEntry)

open Tile.Construction.Seed.MacroSeedValid

end Exposure

section NativePorts

open Tile.Construction.Seed.MacroSeedValid

section SeedEq

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

end SeedEq

end NativePorts

section ItemTwo

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- Reading a generator tile: the face value is one of its six entries, the sixth only on
`+z`. -/
theorem tile_face (f : Fin 6 → GluePort String) (d : Direction 3) (a : String)
    (h : Tile.Construction.Family.Seed.tile f d = some a) :
    ∃ k : Fin 6, f k = some a ∧ (k.val = 5 → d = Tile.Construction.Seed.Closure.up) := by
  unfold Tile.Construction.Family.Seed.tile at h
  split_ifs at h with h0 h1 h2 h3 h4
  · exact ⟨0, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨1, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨2, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨3, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨4, h, fun h' => absurd h' (by decide)⟩
  · refine ⟨5, h, fun _ => ?_⟩
    rcases d with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, Tile.Construction.Seed.Closure.up]

theorem SourcePre.lit {p a : String} (h : p.toList <+: a.toList) :
    SourcePre p a := by
  obtain ⟨tail, ht⟩ := h
  refine ⟨String.ofList tail, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem SourcePre.append {p a : String} (h : SourcePre p a) (tail : String) :
    SourcePre p (a ++ tail) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ tail, String.append_assoc ..⟩

theorem nativeLabel_drp (g : Tile.Construction.Prefix.ProbeReader.Label) :
    drpLabel (Tile.Construction.Labels.DRPSourceNative.nativeLabel g) := by
  have hp : SourcePre "c43-r1-" (Tile.Construction.Prefix.ProbeReader.labelSpell g) := by
    cases g with
    | north port =>
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.northPortSpell,
              Tile.Construction.Prefix.ProbeReader.northBase]
         simp only [String.append_assoc]
         exact SourcePre.append (SourcePre.lit (by decide)) _)
    | guide p s port =>
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.guidePortSpell]
         simp only [String.append_assoc]
         exact SourcePre.append (SourcePre.lit (by decide)) _)
    | resetStart p k =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]
      simp only [String.append_assoc]
      exact SourcePre.append (SourcePre.lit (by decide)) _
  obtain ⟨tail, ht⟩ := hp
  obtain ⟨rest, hr⟩ :=
      Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte
    "c43-r1-" tail "PROBE6.BAD" "DRP.c" (by decide) (by
      intro i hi
      change i < 7 at hi
      interval_cases i <;> decide +kernel +revert)
  obtain ⟨out, ho⟩ := Tile.Construction.Prefix.Q6Lo3ForeignResidual.replace_initial_prefix
    "c43-r1-" rest "c43-r1-DRP:" (by decide)
  unfold Tile.Construction.Labels.DRPSourceNative.nativeLabel
  rw [ht,hr,ho]
  exact ⟨out, rfl⟩

section Census

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Census

end ItemTwo

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

/-- `rlab` always renders in the restart namespace: it is `lab` applied to
`"c43-r1-" ++ family`, so its value is literally `"c43-r1-"` followed by the
rest of the render, for every family name and argument list. -/
theorem rlab_prefix (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args =
      "c43-r1-" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- `Tile.Construction.Labels.SourceSpell.pfx driver` applied to a value that already carries the
restart root renders `"c43-r1-" ++ driver ++ ":"` followed by that value's own
tail, read off the literal 7-character length of `"c43-r1-"`. -/
theorem pfx_of_append (driver tail : String) :
    Tile.Construction.Labels.SourceSpell.pfx driver ("c43-r1-" ++ tail) = "c43-r1-" ++ driver ++
        ":" ++ tail := by
  have hstarts : ("c43-r1-" ++ tail).startsWith "c43-r1-" = true := by
    simp [String.startsWith_string_iff]
  unfold Tile.Construction.Labels.SourceSpell.pfx
  rw [if_pos hstarts, String.toList_append]
  have h7 : ("c43-r1-" : String).toList.length = 7 := by decide
  rw [List.drop_left' h7, String.ofList_toList]

/-- Every frame-zero CDPRIME face spells `"c43-r1-RET:" ++ rest` for some
`rest`: `Tile.Construction.Labels.SourceSpell.pfx "RET" base` strips `base`'s own `"c43-r1-"` and
replaces it, and every CDPRIME base (a `walker.chain`/`rlab` render) carries
that root. -/
theorem cdprime_base_prefix (p : Tile.Construction.Labels.CDprime.Port) :
    ∃ rest, Tile.Construction.Labels.CDprimeSourceSpell.spell p = "c43-r1-RET:" ++ rest := by
  have hconv : ∀ rest : String, "c43-r1-" ++ "RET" ++ ":" ++ rest = "c43-r1-RET:" ++ rest := by
    intro rest; congr 1
  have hmain : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab fam
          args) =
        "c43-r1-RET:" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
    intro fam args
    rw [rlab_prefix, pfx_of_append, hconv]
  cases p with
  | konn => exact ⟨_, hmain "ret" ["konn"]⟩
  | cEdge i => exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.c.tupleText,
      toString i.val]⟩
  | dEntry => exact ⟨_, hmain "ret" ["D", "entry"]⟩
  | dCont => exact ⟨_, hmain "ret" ["D", "cont"]⟩
  | dStop => exact ⟨_, hmain "ret" ["D", "stop"]⟩
  | contEdge i =>
      exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.dcont.tupleText,
      toString i.val]⟩
  | dGate => exact ⟨_, hmain "ret" ["D", "gate"]⟩

/-- Every `LEG` source label is spelled `"c43-word-"` followed by its name. -/
theorem leg_spell_prefix (l : Tile.Construction.Labels.LegSource.Label) :
    (Tile.Construction.Labels.LegSource.spell l).toList.take 9 = ("c43-word-" : String).toList := by
  cases l <;> (try (rename_i b; cases b)) <;> decide

theorem legKeys_prefix : ∀ t ∈ Tile.Construction.Family.FamiliesSmall.legKeys, ∀ (e : Direction 3)
    (l : String),
    t e = some l → l.toList.take 9 = ("c43-word-" : String).toList := by
  intro t ht e l hl
  rw [← Tile.Construction.Labels.LegSource.keys_eq] at ht
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp ht
  obtain ⟨lab, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e l hl
  exact leg_spell_prefix lab

/-- Every generator face of `Tile.Construction.Family.FamiliesSmall.legFamily` spells
`"c43-word-" ++ rest`. -/
theorem legFamily_prefix (i : Tile.Construction.Family.FamiliesSmall.legFamily.Index)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Family.FamiliesSmall.legFamily.gen i e = some l) : ∃ rest, l =
        "c43-word-" ++ rest := by
  have hmem : Tile.Construction.Family.FamiliesSmall.legFamily.gen i ∈
      Tile.Construction.Family.FamiliesSmall.legFamily.stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have hmem2 : Tile.Construction.Family.FamiliesSmall.legFamily.gen i ∈
      Tile.Construction.Family.FamiliesSmall.legKeys := by
    unfold Tile.Construction.Family.FamiliesSmall.legFamily at hmem
    rwa [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset] at hmem
  have htake := legKeys_prefix _ hmem2 e l h
  refine ⟨String.ofList (l.toList.drop 9), ?_⟩
  calc l = String.ofList l.toList := (String.ofList_toList).symm
    _ = String.ofList (l.toList.take 9 ++ l.toList.drop 9) := by rw [List.take_append_drop]
    _ = String.ofList (l.toList.take 9) ++ String.ofList (l.toList.drop 9) := String.ofList_append
    _ = "c43-word-" ++ String.ofList (l.toList.drop 9) := by rw [htake, String.ofList_toList]

open Tile.Construction.Prefix.Stitch in
theorem q6eStitch_source_prefix (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.sourceAllows e l) :
    (∃ rest, l = "c43-r1-r" ++ rest) ∨ (∃ rest, l = "c43-r1-Q" ++ rest) := by
  have hQsplit : "c43-r1-Q6SER-working-reset-even[" =
      "c43-r1-Q" ++ "6SER-working-reset-even[" := by decide
  have hret : "c43-r1-Q6SER-direct-return-even[" =
      "c43-r1-Q" ++ "6SER-direct-return-even[" := by decide
  have hrw : ∀ x : String, namespaceReset x = "c43-r1-Q" ++
      ("6SER-working-reset-even[" ++ (x ++ "]")) := by
    intro x
    unfold namespaceReset
    rw [hQsplit]
    simp only [String.append_assoc]
  have hfirst : ∀ p : ResetPhase, (∃ rest, firstLabel p = "c43-r1-r" ++ rest) ∨
      (∃ rest, firstLabel p = "c43-r1-Q" ++ rest) := by
    intro p
    cases p with
    | tail => exact Or.inl ⟨"eset-start[e,Q6SER-complete]", by decide⟩
    | lowerFirst => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | lowerMiddle => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | west => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | head => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
  have hfinal : ∀ p : ResetPhase, (∃ rest, finalLabel p = "c43-r1-r" ++ rest) ∨
      (∃ rest, finalLabel p = "c43-r1-Q" ++ rest) := by
    intro p
    cases p with
    | tail => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | lowerFirst => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | lowerMiddle => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | west => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | head =>
      exact Or.inr ⟨"6SER-direct-return-even[from-head]", by unfold finalLabel; decide⟩
  have hedge : ∀ (p : ResetPhase) (k : Nat),
      ∃ rest, edge p k = "c43-r1-Q" ++ rest := by
    intro p k
    refine ⟨"6SER-working-reset-even[" ++
        (("c43-r1-edge[" ++ edgeStem p ++ "," ++ toString k ++ "]") ++ "]"), ?_⟩
    unfold Tile.Construction.Prefix.Stitch.edge
    exact hrw _
  rcases h with ⟨p, i, hr⟩ | ⟨b, hr⟩ | ⟨r, hr⟩ | hr
  · have hmem : l = (if i.val = 0 then firstLabel p else edge p (i.val - 1)) ∨
        l = edge p i.val ∨ l = finalLabel p := by
      unfold resetTile at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · by_cases h0 : i.val = 0
      · rw [if_pos h0] at hmem
        rcases hfirst p with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
        · exact Or.inl ⟨rest, hmem.trans hrest⟩
        · exact Or.inr ⟨rest, hmem.trans hrest⟩
      · rw [if_neg h0] at hmem
        obtain ⟨rest, hrest⟩ := hedge p (i.val - 1)
        exact Or.inr ⟨rest, hmem.trans hrest⟩
    · obtain ⟨rest, hrest⟩ := hedge p i.val
      exact Or.inr ⟨rest, hmem.trans hrest⟩
    · rcases hfinal p with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
  · have hmem : l = namespaceReset
        (if b then "c43-r1-reset-tail-fork[e]" else "c43-r1-reset-arrive[e]") ∨
        l = firstLabel (if b then .lowerFirst else .lowerMiddle) ∨ l = firstLabel .head := by
      unfold resetFork at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · exact Or.inr ⟨_, hmem.trans (hrw _)⟩
    · rcases hfirst (if b then .lowerFirst else .lowerMiddle) with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
    · rcases hfirst .head with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
  · unfold Tile.Construction.Prefix.Return.evenFaces Tile.Construction.Prefix.Return.facesWith at hr
    obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hr
    apply Or.inr
    have hQ6RET : "c43-r1-Q6RET-even[" = "c43-r1-Q" ++ "6RET-even[" := by decide
    cases p with
    | fromHead => exact ⟨"6SER-direct-return-even[from-head]", by rw [← hp]; decide⟩
    | toQ0 => exact ⟨"6SER-direct-return-even[to-q0]", by rw [← hp]; decide⟩
    | entrance i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.entrance i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | middle i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.middle i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | terminal i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.terminal i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | forkIn =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .forkIn ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | continuePort =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .continuePort ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | stopPort =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .stopPort ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
  · unfold capReentry at hr
    split_ifs at hr with h1 h2 <;> simp only [Option.some.injEq] at hr
    · exact Or.inr ⟨"6SER-direct-return-even[to-q0]", by rw [← hr]; decide⟩
    · exact Or.inr ⟨"6SEAL-even[c43-r1-edge[Q6SEAL,cap,14]]", by rw [← hr]; decide⟩

theorem race55_base_prefix (b : Tile.Construction.Race.Race55Source.BaseLabel) :
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "guide-fork" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "reset-start" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "north" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "edge" ++ "[" ++ rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "R5-centre-port" ++
        "[" ++ rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "win-climb" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "ret" ++ "[" ++
        rest) := by
  have hrlab : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.rlab fam args =
        "c43-r1-" ++ fam ++ "[" ++ (String.intercalate "," args ++ "]") := by
    intro fam args
    simp [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
        String.append_assoc]
  cases b with
  | guideFork p =>
      exact Or.inl ⟨_, by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _
                              _⟩
  | resetTerminal p => exact Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)
  | launchNorth p => exact Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩))
  | apexEdge p k => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)))
  | centre => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩))))
  | climb => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)))))
  | startEdge k => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell,
          Tile.Construction.Labels.SourceSpell.chain]; exact hrlab _ _⟩)))))
  | aEntry => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)))))
  | ainEdge0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell,
          Tile.Construction.Labels.SourceSpell.chain]; exact hrlab _ _⟩)))))

theorem fup_labelName_prefix (side : Fin 4) (k : Fin 7888) :
    ∃ rest, Tile.Construction.Passes.Fup.String.labelName side k = "c43-r1-F" ++ rest := by
  have hFUP : "c43-r1-FUP" = "c43-r1-F" ++ "UP" := by decide
  have hFAN : "c43-r1-FAN" = "c43-r1-F" ++ "AN" := by decide
  unfold Tile.Construction.Passes.Fup.String.labelName
  split_ifs
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[e,e:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanEven Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[o,o:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"UP" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG k, ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fupPrefix
    rw [hFUP]; simp only [String.append_assoc]

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

/-- No byte of `stripDriver (labelName k)` is the `'#'` that opens the
`#side0` needle: the label grammar's literals contain no `#`, and `stripDriver`
only replaces the leading tag or substitutes the one PRB literal. -/
theorem stripDriver_no_hash (k : Fin 290) :
    ∀ i (_ : i < (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toByteArray.size),
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toByteArray[i] ≠
        ("#side0" : String).toByteArray[0] := by
  have hhash : ("#side0" : String).toByteArray[0] = 35 := by decide +kernel
  have hnb : NoByte 35 (Tile.Construction.Return.SourceDecomposition.stripDriver
      (Tile.Construction.Return.RoleData.labelName k)) :=
    Tile.Construction.Return.LabelShape.stripDriver_noHash k
  intro i hi
  rw [hhash]
  exact hnb i hi

/-- Every face label of a `repairTile?`-built family is `repairName k` for
some source index `k`. -/
theorem repairList_exists_k (L : List (Fin 305)) :
    (Tile.Construction.Family.Family.ofList (L.filterMap
        Tile.Construction.Return.SourceDecomposition.repairTile?)).FaceLabelsIn
      (fun _ ℓ => ∃ k : Fin 290, ℓ = Tile.Construction.Return.SourceDecomposition.repairName
          k) := by
  intro i e l h
  have hmem : (Tile.Construction.Family.Family.ofList
      (L.filterMap Tile.Construction.Return.SourceDecomposition.repairTile?)).gen i ∈
      (Tile.Construction.Family.Family.ofList (L.filterMap
          Tile.Construction.Return.SourceDecomposition.repairTile?)).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  rw [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset, List.mem_filterMap] at hmem
  obtain ⟨j, _, hj⟩ := hmem
  rw [show Tile.Construction.Return.SourceDecomposition.repairTile? j =
      (Tile.Construction.Return.SourceDecomposition.sourceTile? j).map
          (GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName)
      from rfl, Option.map_eq_some_iff] at hj
  obtain ⟨t0, _, hteq⟩ := hj
  rw [← hteq, GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk.symm⟩

theorem faceLabelsIn_restrict {F : Tile.Construction.Family.Family String} {p : F.Index → Prop}
    [DecidablePred p]
    {P : Direction 3 → String → Prop} (hF : F.FaceLabelsIn P) :
    (F.restrict p).FaceLabelsIn P := by
  intro i e l h
  exact hF i.1 e l h

theorem faceLabelsIn_union {F G : Tile.Construction.Family.Family String}
    {P : Direction 3 → String → Prop}
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn P) :
    (F.union G).FaceLabelsIn P := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

/-- Every face label of `repair194` is `repairName k` for some source index
`k` (not sealed to `¬ XLabel`, so the fact can still be carried through one
more `.replace`/`Tile.Construction.Frames.Frozen` wrap). -/
theorem repair194_exists_k :
    Tile.Construction.Return.SourceDecomposition.repair194.FaceLabelsIn
      (fun _ ℓ => ∃ k : Fin 290, ℓ = Tile.Construction.Return.SourceDecomposition.repairName
          k) := by
  refine faceLabelsIn_union (faceLabelsIn_union ?_ (repairList_exists_k _))
    (repairList_exists_k _)
  exact faceLabelsIn_restrict
      (repairList_exists_k Tile.Construction.Return.RoleData.walk11Continuation)

end Tile.Construction.Seed.RootedNative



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

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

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

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A stemmed label is not in the BF namespace.** -/
theorem Stem.not_BFNs {ℓ : String} (h : Stem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  have hp : p.toList <+: (p ++ rest).toList := by
    rw [String.toList_append]; exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hp hb with h' | h'
  · exact h1 h'
  · exact h2 h'

theorem Pre.lit {P ℓ : String} (h : P.toList <+: ℓ.toList) : Pre P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨String.ofList t, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem Pre.append {P ℓ : String} (h : Pre P ℓ) (x : String) : Pre P (ℓ ++ x) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ x, String.append_assoc ..⟩

theorem FaceB.noBF {F : Tile.Construction.Family.Family String} (h : FaceB F) : NoBF F :=
  fun i e l hl => (h i e l hl).not_BFNs

/-- Appending a frame suffix keeps a stem. -/
theorem Stem.label {s : String} (h : Stem s) (j : Fin 4) :
    Stem (Tile.Construction.Frames.Frozen.label j s) :=
  h.append _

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

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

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

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

section Seed

theorem seed_launch_stem : Stem Tile.Construction.Family.Seed.launch := by
  unfold Tile.Construction.Family.Seed.launch; exact Stem.lit (by decide)

theorem tdnLaunch_stem : Stem Tile.Construction.Family.SeedFrozenRoots.tdnLaunch := by
  unfold Tile.Construction.Family.SeedFrozenRoots.tdnLaunch; exact Stem.lit (by decide)

theorem normalize_stem {s : String} (h : Stem s) :
    Stem (Tile.Construction.Family.Seed.normalize s) := by
  unfold Tile.Construction.Family.Seed.normalize
  split_ifs
  · exact seed_launch_stem
  · exact seed_launch_stem.append _
  · exact seed_launch_stem.append _
  · exact seed_launch_stem.append _
  · exact h

theorem bond_stem (k : Nat) (a : String) (h : Tile.Construction.Family.Seed.bond k = some a) :
    Stem a := by
  simp only [Tile.Construction.Family.Seed.bond, Option.some.injEq] at h
  subst h
  ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem rawLaunch_stem (t : Fin 5) : Stem (Tile.Construction.Family.Seed.rawLaunch t) := by
  unfold Tile.Construction.Family.Seed.rawLaunch
  exact seed_launch_stem.append _

theorem tile_stem (f : Fin 6 → GluePort String) (hf : ∀ k a, f k = some a → Stem a)
    (d : Direction 3) (a : String) (h : Tile.Construction.Family.Seed.tile f d = some a) :
        Stem a := by
  obtain ⟨k, hk, -⟩ := Tile.Construction.Seed.RootedNative.tile_face f d a h
  exact hf k a hk

theorem rootAtLaunch_stem (p : Fin 5) (m : Fin 16) (launch : String) (hl : Stem launch)
    (d : Direction 3) (a : String) (h : Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch p m
        launch d = some a) :
    Stem a := by
  unfold Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch at h
  refine tile_stem _ ?_ _ _ h
  intro k b hb
  try dsimp only at hb
  split_ifs at hb
  all_goals first | exact bond_stem _ _ hb | (cases hb; exact hl) | cases hb

/-- **SEED: no BF-namespace label on any face.** -/
theorem seed_faceB : FaceB (r5Inventory.family .seed) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Seed.installed_sound i e l h with
    ⟨p, m, h⟩ | ⟨p, m, t, h⟩ | ⟨m, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.node at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | cases hb
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.root at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | (cases hb; exact rawLaunch_stem _) | cases hb
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.centre at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | cases hb
  · unfold Tile.Construction.Family.SeedFrozenRoots.tdnRoot at h
    split_ifs at h
    · exact rootAtLaunch_stem _ _ _ tdnLaunch_stem _ _ h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h
  · unfold Tile.Construction.Family.SeedFrozenRoots.oddRoot at h
    split_ifs at h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

theorem drp_stem (a : String) : Stem (Tile.Construction.Labels.DRPString.drp a) :=
  ⟨"c43-r1-DRP:", a, by decide, rfl⟩

theorem drpLabel_stem {a : String} (h : Tile.Construction.Seed.RootedNative.drpLabel a) :
    Stem a := by
  obtain ⟨out, rfl⟩ := h
  exact ⟨"c43-r1-DRP:", out, by decide, rfl⟩

theorem oldLaunch_stem (p : Bool) : Stem (Tile.Construction.Labels.DRPString.oldLaunch p) := by
  cases p <;> simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true,
                  ↓reduceIte] <;>
    exact Stem.lit (by decide)

theorem portLabel_stem : Stem Tile.Construction.Labels.DRPString.portLabel := by
  unfold Tile.Construction.Labels.DRPString.portLabel; exact Stem.lit (by decide)

theorem launch_stem (p cont : Bool) :
    Stem (if cont then Tile.Construction.Labels.DRPString.contLaunch p else
                        Tile.Construction.Labels.DRPString.oldLaunch p) := by
  cases cont
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact oldLaunch_stem p
  · simp only [↓reduceIte]; exact drp_stem _

theorem native_TS (t : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) :
    TS (GlueLift.liftTile Tile.Construction.Labels.DRPSourceNative.nativeLabel t) := by
  intro d a ha
  obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  exact drpLabel_stem (Tile.Construction.Seed.RootedNative.nativeLabel_drp g)

theorem station_TS (p b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.stationTiles p b) : TS t := by
  simp only [Tile.Construction.Labels.DRPString.stationTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with (ht | ht) | rfl
  · simp only [Tile.Construction.Labels.DRPSourceNative.nativeTiles,
      Tile.Construction.Labels.DRPSourceNative.nativePiece,
      List.mem_map] at ht
    obtain ⟨_, ⟨⟨q,u⟩, _, rfl⟩, rfl⟩ := ht
    exact native_TS u
  · obtain ⟨⟨q,u⟩, _, rfl⟩ := List.mem_map.mp ht
    exact native_TS u
  · intro d a ha
    unfold Tile.Construction.Labels.DRPString.stationFork at ha
    split_ifs at ha <;> cases ha <;> exact drp_stem _

theorem serial_TS (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfinal : Stem finalFace.2) (i : Fin points.length) :
    TS (Tile.Construction.Labels.DRPString.serialTile points producer incoming edge finalFace
        i) := by
  intro d a ha
  by_cases hz : i.val = 0 <;> by_cases hn : i.val + 1 < points.length
  all_goals
    simp only [Tile.Construction.Labels.DRPString.serialTile, hz, hn, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha with h1 h2 <;> cases ha
  all_goals first
    | exact hin
    | exact hedge _
    | exact hfinal

theorem serial_list_TS (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfinal : Stem finalFace.2) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.serialTiles points producer incoming edge
        finalFace) : TS t := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact serial_TS points producer incoming edge finalFace hin hedge hfinal i

theorem fork_TS (t : PhysicalTile 3 String)
    (ht : ∀ d a, t d = some a → ∃ s, a = Tile.Construction.Labels.DRPString.drp s) : TS t := by
  intro d a ha
  obtain ⟨s, rfl⟩ := ht d a ha
  exact drp_stem s

theorem route_TS (p cont : Bool) (n : Fin 5) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.routeTiles p cont n) : TS t := by
  simp only [Tile.Construction.Labels.DRPString.routeTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with ((ht | rfl) | ht) | ht
  · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (drp_stem _) t ht
  · apply fork_TS
    intro d a ha
    unfold Tile.Construction.Labels.DRPString.tailFork at ha
    split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · obtain ⟨j, _, ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (drp_stem _) t ht
    · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (drp_stem _) t ht
    · apply fork_TS
      intro d a ha
      unfold Tile.Construction.Labels.DRPString.middleFork at ha
      split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (launch_stem p cont) t ht

theorem raw_TS (i : Tile.Construction.Labels.DRPString.SourceRole) :
    TS (Tile.Construction.Labels.DRPString.rawGen i) := by
  rcases i with (⟨s,k⟩ | ⟨r,k⟩) | ⟨p,cont⟩
  · exact station_TS _ _ _ (List.getElem_mem k.isLt)
  · exact route_TS _ _ _ _ (List.mem_of_mem_dropLast (List.getElem_mem k.isLt))
  · intro d a ha
    simp only [Tile.Construction.Labels.DRPString.rawGen,
        Tile.Construction.Labels.DRPString.routeHead, Tile.Construction.Labels.DRPString.headTile]
        at ha
    split_ifs at ha <;> cases ha
    all_goals first
      | exact drp_stem _
      | exact launch_stem p cont
      | exact oldLaunch_stem _

theorem repaired_TS : TS Tile.Construction.Labels.DRPString.repairedHead := by
  intro d a ha
  simp only [Tile.Construction.Labels.DRPString.repairedHead,
      Tile.Construction.Labels.DRPString.headTile] at ha
  split_ifs at ha <;> cases ha
  all_goals first
    | exact drp_stem _
    | exact portLabel_stem

/-- **DRP: every face of every installed DRP frame family is stemmed.** -/
theorem drp_faceB (j : Fin 4) : FaceB (r5Inventory.family (.drp j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1DRP.installed_sound j i e l h
  subst hl
  apply Stem.label
  rcases hs with ⟨r, _, hr⟩ | hr
  · exact raw_TS r _ s hr
  · exact repaired_TS _ s hr

end DRP

/-- A BF-namespace label begins with `c`. -/
theorem BFNs.take1 {l : String} (hb : BFNs l) : l.toList.take 1 = ['c'] := by
  obtain ⟨t, ht⟩ := hb
  rw [← ht, List.take_append_of_le_length (by decide)]
  decide

theorem bfIndex_lt (j : Fin 4) : Tile.Construction.Frames.FrozenBgate.bfIndex j < 4 := by
  unfold Tile.Construction.Frames.FrozenBgate.bfIndex; exact Nat.mod_lt _ (by decide)

/-- The BGATE launch on the `+z` face is a foreign BF port (`lo[e,e:kH.sel,3]`). -/
theorem bfLaunch_foreign (j k : Fin 4) (dir : Direction 3)
    (hd : dir = Tile.Checker.TreeStock.zp) :
    ForeignBF dir (Tile.Construction.Frames.Frozen.label k
        (Tile.Construction.Frames.FrozenBgate.bfLaunch j)) := by
  refine ⟨⟨Tile.Construction.Frames.FrozenBgate.bfIndex j, bfIndex_lt j⟩, k,
    ":north[north17[base,lo[e,e:kH.sel,3]]]", by simp [bfTails], ?_, fun _ => hd⟩
  simp only [Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.FrozenBgate.bfLaunch]

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

theorem mk_cases (a b c d e f : GluePort String) (q : Direction 3) (x : String)
    (h : Tile.Construction.Family.FamiliesSmall.mk a b c d e f q = some x) :
    (f = some x ∧ q = zp) ∨ a = some x ∨ b = some x ∨ c = some x ∨ d = some x ∨
      e = some x := by
  unfold Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · refine Or.inl ⟨h, ?_⟩
    rcases q with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, zp]

theorem omk_cases (a b c d e f : GluePort String) (q : Direction 3) (x : String)
    (h : Tile.Construction.Family.OriginE.mk a b c d e f q = some x) :
    (f = some x ∧ q = zp) ∨ a = some x ∨ b = some x ∨ c = some x ∨ d = some x ∨
      e = some x := by
  unfold Tile.Construction.Family.OriginE.mk at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · refine Or.inl ⟨h, ?_⟩
    rcases q with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, zp]

/-- The frame rotations fix `+z`. -/
theorem perm_zp (j : Fin 4) {e : Direction 3}
    (hz : (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow j.val)).symm e = zp) : e = zp := by
  have h0 : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)).symm zp = zp := by
    fin_cases j <;> rfl
  exact (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)).symm.injective (hz.trans h0.symm)

/-- On the RET literal slot no BF label sits. -/
theorem ret_not_BFNs (j : Fin 4) : ¬ BFNs (Tile.Construction.Frames.Frozen.label j
    "c43-r1-RET:ret[D,gate]") :=
  ((Stem.lit (by decide)).label j).not_BFNs

/-- A BF-namespace face of a framed BGATE key is its `+z` face. -/
theorem frameKey_dir (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) (hb : BFNs l) : e = zp := by
  unfold Tile.Construction.Frames.FrozenBgate.frameKey at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey at ha
  rcases mk_cases _ _ _ _ _ _ _ _ ha with ⟨_, hz⟩ | h1 | h1 | h1 | h1 | h1
  · exact perm_zp j hz
  all_goals first | (cases h1; exact absurd hb (ret_not_BFNs j)) | cases h1

/-- A BF-namespace face of an installed BGATE tile is its `+z` face. -/
theorem bgate_dir (j : Fin 4) (i : (r5Inventory.family (.bgate j)).Index) (e : Direction 3)
    (l : String) (h : (r5Inventory.family (.bgate j)).gen i e = some l) (hb : BFNs l) :
    e = zp := by
  have hmem := Tile.Construction.Family.Family.gen_mem_stock (r5Inventory.family (.bgate j)) i
  generalize (r5Inventory.family (.bgate j)).gen i = t at hmem h
  change t ∈ (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).stock at hmem
  by_cases hj : j.val = 0
  · rw [if_pos hj] at hmem
    simp only [Tile.Construction.Family.FamiliesSmall.bgateFamily,
        Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    subst hmem
    unfold Tile.Construction.Family.FamiliesSmall.bgateKey at h
    rcases mk_cases _ _ _ _ _ _ _ _ h with ⟨_, hz⟩ | h1 | h1 | h1 | h1 | h1
    · exact hz
    all_goals first | (cases h1; exact absurd hb ((Stem.lit (by decide)).not_BFNs)) | cases h1
  · rw [if_neg hj, Tile.Construction.Frames.FrozenBgate.stock_family] at hmem
    rw [Finset.mem_singleton] at hmem
    subst hmem
    exact frameKey_dir j e l h hb

/-- A BF-namespace face of an installed BGATE_SIDE tile is its `+z` face. -/
theorem bgateSide_dir (side outer : Fin 4)
    (i : (r5Inventory.family (.bgateSide side outer)).Index) (e : Direction 3) (l : String)
    (h : (r5Inventory.family (.bgateSide side outer)).gen i e = some l)
    (he : e ≠ Tile.Construction.Frames.FrozenBgateSides.inputDir side outer) (hb : BFNs l) : e =
        zp := by
  have hmem := Tile.Construction.Family.Family.gen_mem_stock
      (r5Inventory.family (.bgateSide side outer)) i
  generalize (r5Inventory.family (.bgateSide side outer)).gen i = t at hmem h
  change t ∈ (Tile.Construction.Frames.FrozenBgateSides.family side outer).stock at hmem
  rw [Tile.Construction.Frames.FrozenBgateSides.stock_family, Finset.mem_singleton] at hmem
  subst hmem
  rw [Tile.Construction.Frames.FrozenBgateSides.key_other side outer e he] at h
  exact frameKey_dir _ e l h hb

/-- A BF-namespace face of the ORIGIN_E gate tile is its `+z` face. -/
theorem originGate_dir (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Family.OriginE.gateTile j e = some l) (hb : BFNs l) : e = zp := by
  fin_cases j <;> simp only [Tile.Construction.Family.OriginE.gateTile] at h <;>
    rcases omk_cases _ _ _ _ _ _ _ _ h with ⟨_, hz⟩ | h1 | h1 | h1 | h1 | h1
  all_goals first
    | exact hz
    | (cases h1; exact absurd hb ((Stem.lit (by decide)).not_BFNs))
    | cases h1

end GateDir

theorem bgate_census (j : Fin 4) : BFCensus (r5Inventory.family (.bgate j)) := by
  intro i e l h hb
  have hdir := bgate_dir j i e l h hb
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i e l h with hl | hl
  · rw [hl] at hb
    exact absurd hb (Stem.not_BFNs (by ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))))
  · rw [hl]; exact bfLaunch_foreign j j e hdir

theorem bgateSide_census (side outer : Fin 4) :
    BFCensus (r5Inventory.family (.bgateSide side outer)) := by
  intro i e l h hb
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e l h with
      ⟨_, hl⟩ | ⟨he, hl⟩
  · have hsplit : "c43-r1-ret[D,gate]#side" = "c43-r1-r" ++ "et[D,gate]#side" := by decide
    have hl' : l = "c43-r1-r" ++
        ("et[D,gate]#side" ++ toString side.val ++ Tile.Construction.Frames.Frozen.suffix
            outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      rw [hsplit]
      simp only [String.append_assoc]
    rw [hl'] at hb
    exact absurd hb (((Stem.lit (by decide)).append _).not_BFNs)
  · have hdir := bgateSide_dir side outer i e l h he hb
    rcases hl with hl | hl
    · rw [hl] at hb
      exact absurd hb (Stem.not_BFNs (by ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))))
    · rw [hl]
      exact bfLaunch_foreign _ _ e hdir

theorem cdprime_faceB (j : Fin 4) : FaceB (r5Inventory.family (.cdprime j)) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some s at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ s
        hs
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    rw [hl']
    exact (Stem.lit (by decide)).append _

theorem leg_faceB (j : Fin 4) : FaceB (r5Inventory.family (.leg j)) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.legFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .leg j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    show Tile.Construction.Family.FamiliesSmall.legFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
    intro i e l h
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.legFamily_prefix i e l h
    rw [hrest]
    exact (Stem.lit (by decide)).append _
  · rw [if_neg hj]
    intro i e l h
    change Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Family.FamiliesSmall.legFamily.gen i) e = some l at h
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    cases hs : Tile.Construction.Family.FamiliesSmall.legFamily.gen i
        ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            j.val)).symm e) with
    | none => simp [hs] at h
    | some s =>
      have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
      obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.legFamily_prefix i _ s hs
      have hl' : l = "c43-word-" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
        rw [← hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
      rw [hl']
      exact (Stem.lit (by decide)).append _

theorem q6d_faceB (j : Fin 4) : FaceB (r5Inventory.family (.q6d j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound
      j i e l h
  obtain ⟨p, hp⟩ := hs
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("ln[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 0 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc, Nat.toString_eq_repr, Fin.val_zero]
    rw [hl']
    exact (Stem.lit (by decide)).append _
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("lo[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 3 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc, Nat.toString_eq_repr, Fin.val_zero]
    rw [hl']
    exact (Stem.lit (by decide)).append _

theorem q6eStitch_faceB (j : Fin 4) : FaceB (r5Inventory.family (.q6eStitch j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rcases Tile.Construction.Seed.RootedNative.q6eStitch_source_prefix _ s hs with
      ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact (Stem.lit (by decide)).append _
  · rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact (Stem.lit (by decide)).append _

theorem race55_faceB (j : Fin 4) : FaceB (r5Inventory.family (.race55 j)) := by
  intro i e l h
  obtain ⟨g, _, hl⟩ := Tile.Construction.Labels.LabelOwnershipRace55.installed_sound j i e l h
  have hl0 : l = Tile.Construction.Race.Race55Source.baseSpell g.2 ++
      ("#side" ++ toString g.1.val ++ Tile.Construction.Frames.Frozen.suffix j) := by
    rw [← hl, Tile.Construction.Race.Race55Source.spell, Tile.Construction.Labels.SourceSpell.side,
        Tile.Construction.Labels.SourceSpell.suffix, Tile.Construction.Frames.Frozen.label,
      String.append_assoc]
  rcases Tile.Construction.Seed.RootedNative.race55_base_prefix g.2 with ⟨rest, hrest⟩ | ⟨rest, hrest⟩ |
      ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩ <;>
    (rw [hl0, hrest]; ((repeat (first | exact Stem.lit (by decide) | apply Stem.append))))

/-- The ORIGIN_E gate head, framed, in the explicit `bfTails` form (`lo[o,o:kH.sel,3]`). -/
theorem originGate_head_eq (j : Fin 4) :
    Tile.Construction.Family.OriginE.frameLabel j
        (Tile.Construction.Passes.Delay.OriginBoundary.gateHead j) =
      "c43-r1-BF" ++ toString (⟨(4 - j.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4).val ++
        ":north[north17[base,lo[o,o:kH.sel,3]]]" ++ Tile.Construction.Frames.Frozen.suffix j := by
  fin_cases j <;> decide

theorem originGate_census (j : Fin 4) : BFCensus (r5Inventory.family (.originGate j)) := by
  intro i e l h hb
  change (Tile.Construction.Family.OriginE.gate j).gen i e = some l at h
  have hmem : (Tile.Construction.Family.OriginE.gate j).gen i ∈
      (Tile.Construction.Family.OriginE.gate j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have heq : (Tile.Construction.Family.OriginE.gate j).gen i =
      Tile.Construction.Family.OriginE.gateTile j := by
    simp only [Tile.Construction.Family.OriginE.gate, Tile.Construction.Family.Family.stock_ofList,
        List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  have hdir := originGate_dir j e l h hb
  rcases Tile.Construction.Passes.Delay.OriginBoundary.gate_face_classification j e l h with hw | hl
  · rw [hb.take1] at hw
    exact absurd hw (by decide)
  · refine ⟨⟨(4 - j.val) % 4, Nat.mod_lt _ (by decide)⟩, j,
      ":north[north17[base,lo[o,o:kH.sel,3]]]", by simp [bfTails], ?_, fun _ => hdir⟩
    rw [hl]
    exact originGate_head_eq j

theorem originSeal_faceB (j : Fin 4) : FaceB (r5Inventory.family (.originSeal j)) := by
  change (Tile.Construction.Family.OriginE.sealFamily j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  intro i e l h
  have hmem : (Tile.Construction.Family.OriginE.sealFamily j).gen i ∈
      (Tile.Construction.Family.OriginE.sealFamily j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have heq : (Tile.Construction.Family.OriginE.sealFamily j).gen i =
      Tile.Construction.Family.OriginE.rotate j Tile.Construction.Family.OriginE.seal0 := by
    simp only [Tile.Construction.Family.OriginE.sealFamily,
        Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s, hs, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.seal0, Tile.Construction.Family.OriginE.mk] at hs
  split_ifs at hs <;> simp only [reduceCtorEq, Option.some.injEq] at hs <;> subst hs
  · have hl' : l = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    rw [hl']
    exact (Stem.lit (by decide)).append _
  · have hl' : l = "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    rw [hl']
    exact (Stem.lit (by decide)).append _

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_faceB (j : Fin 4) :
    FaceB (r5Inventory.family (.originProbeRace j)) := by
  change (Tile.Construction.Family.OriginE.probeRace j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s, hs, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hs
  obtain ⟨s0, _, hs0⟩ := hs
  have hl' : l = "WRITER_ORIGIN_E:" ++ (s0 ++ (if j.val =
      0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  rw [hl']
  exact (Stem.lit (by decide)).append _

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_faceB (j : Fin 4) : FaceB (r5Inventory.family (.originRetCd j)) := by
  change (Tile.Construction.Family.OriginE.retCd j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s, hs, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hs
  obtain ⟨s0, _, hs0⟩ := hs
  have hl' : l = "WRITER_ORIGIN_E:" ++ (s0 ++ (if j.val =
      0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  rw [hl']
  exact (Stem.lit (by decide)).append _

set_option backward.isDefEq.respectTransparency false in
theorem fup_faceB (side : Fin 4) : FaceB (r5Inventory.family (.fup side)) := by
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  rw [show Tile.Construction.Passes.Fup.String.family side =
      Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.sourceFamily side) from rfl,
    show Tile.Construction.Passes.Fup.String.sourceFamily side =
      Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)) from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  rw [hl']
  exact (Stem.lit (by decide)).append _

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Select.SkipRows (NoByte replace_of_noByte replace_one_of_noByte)

/-- The exact side rename of a `c43-r1-BF0` literal whose tail has no `B`. -/
theorem fan_side_bf_aux (side : Fin 4) (T : String)
    (h0 : 0 < ("c43-r1-" ++ ("BF0" ++ T)).utf8ByteSize)
    (hA : NoByte 65 ("c43-r1-" ++ ("BF0" ++ T))) (hT0 : 0 < T.utf8ByteSize)
    (hB : NoByte 66 T) :
    Tile.Construction.Passes.Fan.String.sideSpell side ("c43-r1-" ++ ("BF0" ++ T)) =
      "c43-r1-BF" ++ toString side.val ++ T := by
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  have hmerge : ("c43-r1-" : String) ++ ("BF" ++ toString side.val) =
      "c43-r1-BF" ++ toString side.val := by
    rw [← String.append_assoc, show ("c43-r1-" ++ "BF" : String) = "c43-r1-BF" by decide]
  rw [replace_of_noByte ("c43-r1-" ++ ("BF0" ++ T)) "FAN0" ("FAN" ++ toString side.val)
      (by decide) h0 1 (by decide) 65 (by decide) hA,
    replace_one_of_noByte "c43-r1-" "BF0" T ("BF" ++ toString side.val) (by decide)
      (by decide) hT0 (by decide) 66 (by decide) (by decide) hB, hmerge]

/-- The exact side rename of a BF handoff. -/
theorem fan_side_bf (side : Fin 4) (T : String) (hT : T ∈ bfTails) :
    Tile.Construction.Passes.Fan.String.sideSpell side ("c43-r1-" ++ ("BF0" ++ T)) =
      "c43-r1-BF" ++ toString side.val ++ T := by
  simp only [bfTails, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fan_side_bf_aux side _ (by decide) (by decide) (by decide) (by decide)

/-- A side-renamed `FAN0` label begins with the separating stem `c43-r1-F`. -/
theorem fan_fan0_stem (side : Fin 4) (s : String) (hs : Pre "c43-r1-FAN0" s) :
    Stem (Tile.Construction.Passes.Fan.String.sideSpell side s) := by
  obtain ⟨r, rfl⟩ := hs
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  have h0 : ("c43-r1-FAN0" : String) ++ r = "c43-r1-" ++ ("FAN0" ++ r) := by
    rw [← String.append_assoc]; rfl
  rw [h0]
  obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" r "FAN0" ("FAN" ++ toString side.val)
    (by decide) (by decide)
  rw [h1]
  have h1' : "c43-r1-" ++ ("FAN" ++ toString side.val ++ t1) =
      "c43-r1-F" ++ ("AN" ++ toString side.val ++ t1) := by
    simp only [← String.append_assoc]; rfl
  rw [h1']
  obtain ⟨t2, h2⟩ := replace_keep "c43-r1-F" ("AN" ++ toString side.val ++ t1) "BF0"
    ("BF" ++ toString side.val) (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

end Fan

set_option backward.isDefEq.respectTransparency false in
theorem retBase_faceB (hret : RetCodebookBF) : FaceB
    Tile.Construction.Return.SourceDecomposition.base := by
  intro i e l h
  cases i with
  | inl i =>
    change Tile.Construction.Return.SourceDecomposition.native255.gen i e = some l at h
    simp only [Tile.Construction.Return.SourceDecomposition.native255,
        Tile.Construction.Family.Family.map, Function.comp_apply,
      GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨k, _, hk⟩ := h
    rw [← hk]
    exact Stem.lit (hret k).1
  | inr i =>
    change Tile.Construction.Return.SourceDecomposition.repair194.gen i e = some l at h
    obtain ⟨k, hl⟩ := Tile.Construction.Seed.RootedNative.repair194_exists_k i e l h
    rw [hl, show Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" from rfl]
    exact (Stem.lit (hret k).2).append _

set_option backward.isDefEq.respectTransparency false in
theorem ret_faceB (hret : RetCodebookBF) (j : Fin 4) : FaceB (r5Inventory.family (.ret j)) := by
  change (Tile.Construction.Return.Side.retFamily j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  rw [show Tile.Construction.Return.Side.retFamily j =
      Tile.Construction.Frames.Frozen.family j Tile.Construction.Return.SourceDecomposition.base
    from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨k, hk, hl⟩ := h
  rw [← hl]
  exact (retBase_faceB hret i _ k hk).label j

set_option backward.isDefEq.respectTransparency false in
theorem sideBase_faceB (hret : RetCodebookBF) (s : Fin 4) :
    FaceB (Tile.Construction.Return.Side.sideBase s) := by
  intro i e l h
  simp only [Tile.Construction.Return.Side.sideBase, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    Tile.Construction.Return.Side.sideTile, Option.map_eq_some_iff] at h
  obtain ⟨k0, hk0, hl⟩ := h
  obtain ⟨k, hkeq⟩ := Tile.Construction.Seed.RootedNative.repair194_exists_k i _ k0 hk0
  have hno := Tile.Construction.Seed.RootedNative.stripDriver_no_hash k
  have hsplit : Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" := rfl
  obtain ⟨tail', htail'⟩ :=
      Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)) "#side0" "#side0"
      ("#side" ++ toString s.val) (by decide) hno
  rw [← hl]
  unfold Tile.Construction.Return.Side.sideLabel
  rw [hkeq, hsplit, htail']
  exact (Stem.lit (hret k).2).append _

set_option backward.isDefEq.respectTransparency false in
theorem retSide_faceB (hret : RetCodebookBF) (s : Fin 3) (j : Fin 4) :
    FaceB (r5Inventory.family (.retSide s j)) := by
  change (Tile.Construction.Return.Side.sideFamily (Tile.Construction.Return.Side.sideOfId s)
      j).FaceLabelsIn
    (fun _ ℓ => Stem ℓ)
  rw [show Tile.Construction.Return.Side.sideFamily (Tile.Construction.Return.Side.sideOfId s) j =
      Tile.Construction.Frames.Frozen.family j (Tile.Construction.Return.Side.sideBase
          (Tile.Construction.Return.Side.sideOfId s))
      from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨k, hk, hl⟩ := h
  rw [← hl]
  exact (sideBase_faceB hret (Tile.Construction.Return.Side.sideOfId s) i _ k hk).label j

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertSel

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft replace_keep replace_hit NoStartIn)

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem σk_opp (d : Direction 3) : (σk k d).opposite = σk k d.opposite :=
  (Geometry.QuarterTurn.rotateDirection_opposite _ d).symm

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Take.LastClosed
section

set_option autoImplicit false

namespace Tile.Construction.Take.LastClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind xp zp)

open Tile.Construction.Native.SelectClassifier (selectData commitKind commitTile renderSelect renderedCommit storeClass)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel SourceWrite StateName wrap_eq)

theorem framePerm_symm_zp (i : Fin 4) : (framePerm i).symm zp = zp := by
  fin_cases i <;> rfl

theorem framePerm_zp (i : Fin 4) : framePerm i zp = zp := by
  have h := congrArg (framePerm i) (framePerm_symm_zp i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end Tile.Construction.Take.LastClosed



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem retCodebookBF : Tile.Construction.Labels.BFNamespaceCensus.RetCodebookBF :=
  Tile.Construction.Return.DescriptorFacts.retCodebookBF

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Orientation.CertSelNativeProved
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.CertSelNativeProved

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling (spell nativeSpell? evenTemplates stationNames keyNames stationStateNames stationPositiveQOrder)

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Fibres (StockLabel)

open Tile.Construction.Select.CertNative (Checked X0 SelExhaustion)

open Tile.Construction.Labels.SelExhaustion (CL tab oddD σk σk_opp DigitBF)

open Tile.Construction.Labels.BFNamespaceCensus (BFNs ForeignBF bfTails Stem Pre)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.CertSel (CertSel)

section Checks

theorem mem_shapes4 (b bp : Bool) : (b, bp) ∈ shapes4 := by
  cases b <;> cases bp <;> decide

/-- `faceCheck` reads only the shapes. -/
theorem faceCheck_congr {D E : Data} (hs : D.slots = E.slots) : faceCheck D = faceCheck E := by
  unfold faceCheck
  rw [hs]

/-- `classCheck` reads only the shapes and the extras. -/
theorem classCheck_congr {D E : Data} (hs : D.slots = E.slots) (he : D.extras = E.extras) :
    classCheck D = classCheck E := by
  unfold classCheck
  rw [hs, he]

theorem faceCheck_BF : faceCheck BF.data = true := by decide +kernel

theorem faceCheck_BF1e : faceCheck BF1e.data = true :=
  (faceCheck_congr BF1e.slots_eq).trans faceCheck_BF

theorem faceCheck_BF2e : faceCheck BF2e.data = true :=
  (faceCheck_congr BF2e.slots_eq).trans faceCheck_BF

theorem faceCheck_BF3e : faceCheck BF3e.data = true :=
  (faceCheck_congr BF3e.slots_eq).trans faceCheck_BF

theorem classCheck_BF : classCheck BF.data = true := by decide +kernel

theorem classCheck_BF1e : classCheck BF1e.data = true :=
  (classCheck_congr BF1e.slots_eq BF1e.extras_eq).trans classCheck_BF

theorem classCheck_BF2e : classCheck BF2e.data = true :=
  (classCheck_congr BF2e.slots_eq BF2e.extras_eq).trans classCheck_BF

theorem classCheck_BF3e : classCheck BF3e.data = true :=
  (classCheck_congr BF3e.slots_eq BF3e.extras_eq).trans classCheck_BF

theorem faceCheck_tab (k : Fin 4) : faceCheck (tab k).base.data = true :=
  match k with
  | 0 => faceCheck_BF
  | 1 => faceCheck_BF1e
  | 2 => faceCheck_BF2e
  | 3 => faceCheck_BF3e

theorem classCheck_tab (k : Fin 4) : classCheck (tab k).base.data = true :=
  match k with
  | 0 => classCheck_BF
  | 1 => classCheck_BF1e
  | 2 => classCheck_BF2e
  | 3 => classCheck_BF3e

theorem faceOK_of {D : Data} (hf : faceCheck D = true) (b bp : Bool) (x : Slot)
    (hx : x ∈ D.slots b bp) (e : Direction 3) : faceOK b x e = true := by
  unfold faceCheck at hf
  have h1 := List.all_eq_true.mp hf (b, bp) (mem_shapes4 b bp)
  have h2 := List.all_eq_true.mp h1 x hx
  exact List.all_eq_true.mp h2 e (mem_directions e)

theorem classOK_of {D : Data} (hc : classCheck D = true) (b bp : Bool) (x : Slot)
    (hx : x ∈ D.slots b bp) (e : Direction 3) : classOK b bp x.2.1 e = true := by
  simp only [classCheck, Bool.and_eq_true] at hc
  have h1 := List.all_eq_true.mp hc.1 (b, bp) (mem_shapes4 b bp)
  have h2 := List.all_eq_true.mp h1 x hx
  exact List.all_eq_true.mp h2 e (mem_directions e)

theorem classOK_four {b bp : Bool} {κ : Kind} {e : Direction 3} (h : classOK b bp κ e = true)
    {c : ℕ} {A : List Sel} (hf : κ.face e = some (c, A)) (hc : c = 4) : e ≠ zm := by
  unfold classOK at h
  rw [hf] at h
  subst hc
  have h' : ((!(decide ((4 : ℕ) ∈ dupList)) ||
      (b && decide (bp = dupBp 4) && decide (A = [Sel.s]))) &&
      (decide ((4 : ℕ) ≠ 4) || decide (e ≠ zm))) = true := h
  simp only [Bool.and_eq_true] at h'
  intro hzm
  rw [hzm] at h'
  exact absurd h'.2 (by decide)

end Checks

section Checked

set_option backward.isDefEq.respectTransparency false in
/-- **A checked face is a non-exempt slot face at a row of its shape**, carrying an internal
class, the fork head label or the fork launch label. -/
theorem checked_data (T : BFSelectTable) (hf : faceCheck T.base.data = true) (t : PTile)
    (e : Direction 3) (hc : Checked T t e) (l : Label) (hte : t e = some l) :
    ∃ (r : Row) (x : Slot) (c : ℕ) (A : List Sel), r ∈ T.base.data.rows ∧
      x ∈ T.base.data.slots r.b r.bp ∧ x.2.1.face e = some (c, A) ∧
      l = (c, A.map (evalSel T.base.data.keyOf r)) ∧ FaceKind c A e := by
  obtain ⟨s, σ, final, m, hm, rfl, hn⟩ := hc
  change m ∈ (T.base.data.slots σ.1 (T.base.data.pick s σ.1 σ.2).1).map
    (T.base.data.slotEntry (T.base.data.rowOf s σ.1 σ.2) (T.base.data.altOf s σ.1 σ.2)) at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have hr : T.base.data.rowOf s σ.1 σ.2 ∈ T.base.data.rows :=
    T.base.wf.rowOf_mem s s.isLt σ.1 σ.2
  change T.base.data.tile x.2.1 (T.base.data.rowOf s σ.1 σ.2) e = some l at hte
  rw [Data.tile_apply] at hte
  obtain ⟨⟨c, A⟩, hface, hl⟩ := Option.map_eq_some_iff.mp hte
  change Tile.ATAM.nbr x.1 e ∉
    ({Data.readGuard σ.1, Data.exitGuard final} : Finset (Position 3)) ∪ {pos (-1) 1 0} at hn
  have hnp : Tile.ATAM.nbr x.1 e ≠ pos (-1) 1 0 := fun h =>
    hn (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hng : Tile.ATAM.nbr x.1 e ≠ Data.readGuard σ.1 := fun h =>
    hn (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self _ _))
  have hok := faceOK_of hf σ.1 (T.base.data.pick s σ.1 σ.2).1 x hx e
  unfold faceOK at hok
  rw [hface] at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨T.base.data.rowOf s σ.1 σ.2, x, c, A, hr, hx, hface, hl.symm, ?_⟩
  rcases hok with (((h1 | h2) | h3) | h4) | h5
  · exact absurd h1 hnp
  · exact absurd h2 hng
  · exact Or.inl h3
  · exact Or.inr (Or.inl ⟨h4.1.1, h4.1.2, h4.2⟩)
  · exact Or.inr (Or.inr ⟨h5.1.1, h5.1.2, h5.2⟩)

/-- `checked_data` for a checked label (`CL`). -/
theorem cl_data (T : BFSelectTable) (hf : faceCheck T.base.data = true) (l : Label)
    (hl : CL T l) :
    ∃ (r : Row) (x : Slot) (e : Direction 3) (c : ℕ) (A : List Sel), r ∈ T.base.data.rows ∧
      x ∈ T.base.data.slots r.b r.bp ∧ x.2.1.face e = some (c, A) ∧
      l = (c, A.map (evalSel T.base.data.keyOf r)) ∧ FaceKind c A e := by
  obtain ⟨t, e, hc, hte⟩ := hl
  obtain ⟨r, x, c, A, hr, hx, hface, hl, hk⟩ := checked_data T hf t e hc l hte
  exact ⟨r, x, e, c, A, hr, hx, hface, hl, hk⟩

/-- A checked label is a stock label. -/
theorem cl_stock (k : Fin 4) (l : Label) (hl : CL (tab k) l) : StockLabel k l := by
  obtain ⟨r, x, e, c, A, hr, hx, hface, rfl, -⟩ := cl_data (tab k) (faceCheck_tab k) l hl
  refine ⟨(tab k).base.data.tile x.2.1 r, ?_, e, ?_⟩
  · rw [← tab_data k]
    exact (tab k).base.data.tile_mem_stock r hr x hx
  · rw [Data.tile_apply, hface]
    rfl

end Checked

section H023

/-- **`H0`**: every checked label spells into the side-`k` namespace. -/
theorem H0 (k : Fin 4) : ∀ l, CL (tab k) l → DigitBF k (spell k (false, l)) :=
  fun l hl => Tile.Construction.Select.StaticProved.h0 k l (cl_stock k l hl)

end H023

section H1

end H1

section Strings

end Strings

section Fan

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Fan.Core (gateTile westTile)

theorem noReader_twoport (din : Direction 3) (gin : Tile.Construction.Passes.Fan.Core.Label)
    (outPort : Option (Direction 3 × Tile.Construction.Passes.Fan.Core.Label))
    (hin : ∀ q, gin ≠ .bfReaderStart q)
    (hout : ∀ d g, outPort = some (d, g) → ∀ q, g ≠ .bfReaderStart q) :
    NoReader (fun e => if e = din then some gin else selPort outPort e) := by
  intro e q h
  by_cases he : e = din
  · simp only [he, ↓reduceIte] at h
    exact hin q (Option.some.inj h)
  · simp only [he, ↓reduceIte] at h
    cases outPort with
    | none => simp [selPort] at h
    | some dg =>
      obtain ⟨d, g⟩ := dg
      simp only [selPort] at h
      by_cases hed : e = d
      · simp only [hed, ↓reduceIte] at h
        exact hout d g rfl q (Option.some.inj h)
      · simp [hed] at h

set_option backward.isDefEq.respectTransparency false in
theorem noReader_serialTile (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Fan.Core.Label) (edge : ℕ → Tile.Construction.Passes.Fan.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Fan.Core.Label)) (i : Fin xs.length)
    (hin : ∀ q, incoming ≠ .bfReaderStart q)
    (hedge : ∀ k q, edge k ≠ .bfReaderStart q)
    (hfinal : ∀ d g, finalPort = some (d, g) → ∀ q, g ≠ .bfReaderStart q) :
    NoReader (serialTile xs producer incoming edge finalPort i) := by
  have hIn : ∀ q,
      (if i.val = 0 then incoming else edge (i.val - 1)) ≠ .bfReaderStart q := by
    intro q
    split_ifs
    · exact hin q
    · exact hedge _ q
  have hOut : ∀ d g,
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) = some (d, g) →
      ∀ q, g ≠ .bfReaderStart q := by
    intro d g h q
    split_ifs at h with hnext
    · cases h
      exact hedge _ q
    · exact hfinal d g h q
  exact
    (noReader_twoport
      (toward (point xs i) (prior xs producer i))
      (if i.val = 0 then incoming else edge (i.val - 1))
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) hIn hOut)

theorem noReader_tailFork (p : Tile.Construction.Passes.Fan.Core.Parity) : NoReader (tailForkTile p) := by
  intro e q
  simp only [tailForkTile]
  split_ifs <;> simp

theorem noReader_middleFork (p : Tile.Construction.Passes.Fan.Core.Parity) : NoReader (middleForkTile p) := by
  intro e q
  simp only [middleForkTile]
  split_ifs <;> simp

theorem noReader_west (p : Tile.Construction.Passes.Fan.Core.Parity) (i : Fin 30) : NoReader (westTile p i) := by
  intro e q
  simp only [westTile]
  split_ifs <;> simp

theorem noReader_gate (p : Tile.Construction.Passes.Fan.Core.Parity) (k : Tile.Construction.Passes.Fan.Core.Bay) :
    NoReader (gateTile p k) := by
  intro e q
  simp only [gateTile]
  split_ifs <;> simp

theorem noReader_head (p : Tile.Construction.Passes.Fan.Core.Parity) (x : ℤ) (i : Fin (headPoints x).length) :
    NoReader (headTile p x i) := by
  intro e q h
  simp only [headTile] at h
  split_ifs at h with hz
  · split at h
    · simp at h
    · exact noReader_serialTile (headPoints x) (x, 8, 5) (.route p .upperStart)
        (fun k => .route p (.headEdge k)) none i (fun q h => by cases h)
        (fun k q h => by simp at h) (fun d g h => by cases h) e q h
  · exact noReader_serialTile (headPoints x) (x, 8, 5) (.route p .upperStart)
      (fun k => .route p (.headEdge k)) none i (fun q h => by cases h)
      (fun k q h => by simp at h) (fun d g h => by cases h) e q h

/-- **No route role carries the reader-start label.** -/
theorem roleTile_noReader (p : Tile.Construction.Passes.Fan.Core.Parity) (r : Role) : NoReader (roleTile p r) := by
  cases r with
  | tail i =>
    change NoReader (serialTile (tailPoints 31) (31, 1, 0)
      (.resetStart p .live) (fun k => .route p (.tailEdge k))
      (some (Tile.Checker.TreeStock.xm, .route p .tailFork)) i)
    refine noReader_serialTile _ _ _ _ _ i ?_ ?_ ?_
    · intro q h; cases h
    · intro k q h; simp at h
    · intro d g h q h'; cases h; cases h'
  | tailFork => exact noReader_tailFork p
  | lowerFirst i =>
    change NoReader (serialTile (lowerPoints true 31) (31, 8, 5)
      (.route p (.lowerStart true)) (fun k => .route p (.lowerEdge true k))
      (some (Tile.Checker.TreeStock.xm, .west p .entrance)) i)
    refine noReader_serialTile _ _ _ _ _ i ?_ ?_ ?_
    · intro q h; cases h
    · intro k q h; simp at h
    · intro d g h q h'; cases h; cases h'
  | lowerMiddle i =>
    change NoReader (serialTile (lowerPoints false 31) (31, 8, 5)
      (.route p (.lowerStart false)) (fun k => .route p (.lowerEdge false k))
      (some (Tile.Checker.TreeStock.xm, .west p .entrance)) i)
    refine noReader_serialTile _ _ _ _ _ i ?_ ?_ ?_
    · intro q h; cases h
    · intro k q h; simp at h
    · intro d g h q h'; cases h; cases h'
  | west i => exact noReader_west p i
  | middleFork => exact noReader_middleFork p
  | head i => exact noReader_head p (-1) i
  | gate bay => exact noReader_gate p bay

set_option backward.isDefEq.respectTransparency false in
/-- **No FAN-owned source tile carries the reader-start label.**  Station pieces: every shared
label occurrence is the header LU's launch (`station_face_private_or_entry`); route roles: the
walk above. -/
theorem own_noReader (i : Tile.Construction.Passes.Fan.String.ownFamily.Index) (e : Direction 3)
    (q : Tile.Construction.Passes.Fan.Core.Parity) :
    Tile.Construction.Passes.Fan.String.ownFamily.gen i e ≠ some (.bfReaderStart q) := by
  cases i with
  | inl i =>
    intro h
    change Tile.Construction.Passes.Fan.Station.stationTile i e = some _ at h
    have hm : ((Tile.Construction.Passes.Fan.Station.stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) ∈
        Tile.Construction.Passes.Fan.Station.stationPiece i.1.1 i.1.2.1 i.1.2.2 := List.getElem_mem i.2.isLt
    rcases Tile.Construction.Passes.Fan.OpenFaces.station_face_private_or_entry _ _ _ _ hm e _ h with
      hp | ⟨-, -, -, hg⟩
    · exact hp (by simp [Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel])
    · cases hg
  | inr i => exact roleTile_noReader i.1 i.2 e q

open Tile.Construction.Passes.Fan.Spelling (northPortSpell northBase guidePortSpell
  excursionPortSpell routePortSpell) in
open Tile.Construction.Passes.Fan.Core (westPortSpell gateWireSpell) in
/-- The source FAN labels: the two launchers, the reader start, or a `FAN0`-namespace label
(`Tile.Construction.Labels.BFNamespaceCensus.fan_spell_cases`, with the two BF constructors kept apart). -/
theorem fan_g_cases (g : Tile.Construction.Passes.Fan.Core.Label) :
    (∃ p, g = .bfLaunch p) ∨ (∃ p, g = .bfReaderStart p) ∨
      Pre "c43-r1-FAN0" (Tile.Construction.Passes.Fan.Spelling.spell g) := by
  cases g with
  | bfLaunch p => exact Or.inl ⟨p, rfl⟩
  | bfReaderStart p => exact Or.inr (Or.inl ⟨p, rfl⟩)
  | north g =>
    right; right
    cases g <;> (dsimp only [Tile.Construction.Passes.Fan.Spelling.spell, northPortSpell, northBase]; try simp only []) <;> ((repeat (first | apply Tile.Construction.Labels.BFNamespaceCensus.Pre.append | exact Tile.Construction.Labels.BFNamespaceCensus.Pre.lit (by decide))))
  | guide p s g =>
    right; right
    cases g <;> (dsimp only [Tile.Construction.Passes.Fan.Spelling.spell, guidePortSpell]; try simp only []) <;> ((repeat (first | apply Tile.Construction.Labels.BFNamespaceCensus.Pre.append | exact Tile.Construction.Labels.BFNamespaceCensus.Pre.lit (by decide))))
  | excursion p s b g =>
    right; right
    cases g <;> (dsimp only [Tile.Construction.Passes.Fan.Spelling.spell, excursionPortSpell]; try simp only []) <;> ((repeat (first | apply Tile.Construction.Labels.BFNamespaceCensus.Pre.append | exact Tile.Construction.Labels.BFNamespaceCensus.Pre.lit (by decide))))
  | resetStart p k =>
    right; right
    (dsimp only [Tile.Construction.Passes.Fan.Spelling.spell]; try simp only []); ((repeat (first | apply Tile.Construction.Labels.BFNamespaceCensus.Pre.append | exact Tile.Construction.Labels.BFNamespaceCensus.Pre.lit (by decide))))
  | west p g =>
    right; right
    cases g <;> (dsimp only [Tile.Construction.Passes.Fan.Spelling.spell, westPortSpell]; try simp only []) <;> ((repeat (first | apply Tile.Construction.Labels.BFNamespaceCensus.Pre.append | exact Tile.Construction.Labels.BFNamespaceCensus.Pre.lit (by decide))))
  | route p g =>
    right; right
    cases g <;> (dsimp only [Tile.Construction.Passes.Fan.Spelling.spell, routePortSpell]; try simp only []) <;> ((repeat (first | apply Tile.Construction.Labels.BFNamespaceCensus.Pre.append | exact Tile.Construction.Labels.BFNamespaceCensus.Pre.lit (by decide))))
  | gateWire p k =>
    right; right
    (dsimp only [Tile.Construction.Passes.Fan.Spelling.spell, gateWireSpell]; try simp only []); ((repeat (first | apply Tile.Construction.Labels.BFNamespaceCensus.Pre.append | exact Tile.Construction.Labels.BFNamespaceCensus.Pre.lit (by decide))))

/-- The launcher labels, spelled: the two `lo` `H.out` tails. -/
theorem launch_tail (p : Tile.Construction.Passes.Fan.Core.Parity) : ∃ T ∈ bfTails, T ≠ lnE ∧
    Tile.Construction.Passes.Fan.Spelling.spell (.bfLaunch p) = "c43-r1-" ++ ("BF0" ++ T) := by
  cases p
  · exact ⟨":north[north17[base,lo[e,e:kH.out,3]]]", by simp [bfTails], by decide, by decide⟩
  · exact ⟨":north[north17[base,lo[o,o:kH.out,3]]]", by simp [bfTails], by decide, by decide⟩

end Fan

section H4

theorem σk_zm (k : Fin 4) : σk k zm = zm := by
  have h1 : σk k zp = zp := Tile.Construction.Take.LastClosed.framePerm_zp k
  have h2 := σk_opp k zp
  rw [h1] at h2
  exact h2.symm

/-- A face received through `+z` is a `-z` source face. -/
theorem e_zm_of (k : Fin 4) (e : Direction 3) (hd : (σk k e).opposite = zp) : e = zm := by
  have h1 : σk k e = zm := by
    rw [← Direction.opposite_opposite (σk k e), hd]
    rfl
  rw [← σk_zm k] at h1
  exact (Tile.Construction.Take.LastClosed.framePerm k).injective h1

set_option backward.isDefEq.respectTransparency false in
/-- **`H4`.** -/
theorem H4_proof (k : Fin 4) : ∀ t e l, Checked (tab k) t e → t e = some l →
    ¬ FBc (σk k e).opposite
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l))) := by
  intro t e l hc hte ⟨fam, hf, i, h⟩
  have hl : CL (tab k) l := ⟨t, e, hc, hte⟩
  have hLd : DigitBF k (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l))) :=
    (H0 k l hl).append _
  have hb : BFNs (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l))) :=
    hLd.BFNs
  -- the `(4, [1])` label is never on a `-z` face
  have hne4 : e = zm → l ≠ (4, [1]) := by
    intro hzm h41
    obtain ⟨r, x, c, A, hr, hx, hface, hleq, -⟩ :=
      checked_data (tab k) (faceCheck_tab k) t e hc l hte
    have hc4 : c = 4 := by rw [h41] at hleq; exact (Prod.mk.inj hleq).1.symm
    exact classOK_four (classOK_of (classCheck_tab k) r.b r.bp x hx e) hface hc4 hzm
  -- a foreign port on a `+z`-received face: contradiction
  have hport : ∀ hd : (σk k e).opposite = zp,
      ForeignBF (σk k e).opposite
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l))) → False := by
    rintro hd ⟨d, k', T, hT, heq, -⟩
    exact hne4 (e_zm_of k e hd) (checked_tail k l hl _ d k' T hT heq).1
  cases fam with
  | cbp s => exact hf s rfl
  | bgate j =>
    exact hport (Tile.Construction.Labels.BFNamespaceCensus.bgate_dir j i _ _ h hb)
      (Tile.Construction.Labels.BFNamespaceCensus.bgate_census j i _ _ h hb)
  | bgateSide side outer =>
    rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i _ _ h with
      ⟨-, hl'⟩ | ⟨hne, -⟩
    · have hsplit : "c43-r1-ret[D,gate]#side" = "c43-r1-r" ++ "et[D,gate]#side" := by decide
      have hl'' : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l)) =
          "c43-r1-r" ++ ("et[D,gate]#side" ++ toString side.val ++ Tile.Construction.Frames.Frozen.suffix outer) := by
        rw [hl']
        unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel Tile.Construction.Frames.Frozen.label
        rw [hsplit]
        simp only [String.append_assoc]
      rw [hl''] at hb
      exact absurd hb (((Tile.Construction.Labels.BFNamespaceCensus.Stem.lit (by decide)).append _).not_BFNs)
    · exact hport (Tile.Construction.Labels.BFNamespaceCensus.bgateSide_dir side outer i _ _ h hne hb)
        (Tile.Construction.Labels.BFNamespaceCensus.bgateSide_census side outer i _ _ h hb)
  | originGate j =>
    have hF := Tile.Construction.Labels.BFNamespaceCensus.originGate_census j i _ _ h hb
    change (Tile.Construction.Family.OriginE.gate j).gen i _ = some _ at h
    have hmem : (Tile.Construction.Family.OriginE.gate j).gen i ∈ (Tile.Construction.Family.OriginE.gate j).stock :=
      Tile.Construction.Family.Family.gen_mem_stock _ i
    have heq : (Tile.Construction.Family.OriginE.gate j).gen i = Tile.Construction.Family.OriginE.gateTile j := by
      simp only [Tile.Construction.Family.OriginE.gate, Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
        List.mem_singleton] at hmem
      exact hmem
    rw [heq] at h
    exact hport (Tile.Construction.Labels.BFNamespaceCensus.originGate_dir j _ _ h hb) hF
  | fan side =>
    change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame side) ((Tile.Construction.Passes.Fan.String.sourceFamily side).gen i) _ =
      some _ at h
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    obtain ⟨s, hs, hl'⟩ := Option.map_eq_some_iff.mp h
    change (Tile.Construction.Passes.Fan.String.ownFamily.gen i _).map (Tile.Construction.Passes.Fan.String.labelName side) = some s at hs
    obtain ⟨g, hg, hgs⟩ := Option.map_eq_some_iff.mp hs
    subst hgs
    rcases fan_g_cases g with ⟨p, rfl⟩ | ⟨p, rfl⟩ | hpre
    · obtain ⟨T, hTm, hTne, hTe⟩ := launch_tail p
      have hL : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l)) =
          "c43-r1-BF" ++ toString side.val ++ T ++
            Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Fan.String.outerFrame side) := by
        rw [← hl']
        unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Passes.Fan.String.labelName
        rw [hTe, Tile.Construction.Labels.BFNamespaceCensus.fan_side_bf side T hTm]
      exact hTne (checked_tail k l hl _ side _ T hTm hL).2
    · exact own_noReader i _ p hg
    · rw [← hl'] at hb
      unfold Tile.Construction.Passes.Fan.String.labelName at hb
      exact absurd hb (((Tile.Construction.Labels.BFNamespaceCensus.fan_fan0_stem side _ hpre).label _).not_BFNs)
  | cdprime j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.cdprime_faceB j).noBF i _ _ h)
  | drp j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.drp_faceB j).noBF i _ _ h)
  | f j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.f_faceB j).noBF i _ _ h)
  | fup side => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.fup_faceB side).noBF i _ _ h)
  | leg j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.leg_faceB j).noBF i _ _ h)
  | originProbeRace j =>
    exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.originProbeRace_faceB j).noBF i _ _ h)
  | originRetCd j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.originRetCd_faceB j).noBF i _ _ h)
  | originSeal j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.originSeal_faceB j).noBF i _ _ h)
  | q6d j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.q6d_faceB j).noBF i _ _ h)
  | q6eStitch j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.q6eStitch_faceB j).noBF i _ _ h)
  | q6e j =>
    exact absurd hb
      (Tile.Construction.Labels.BFNamespaceCensus.q6e_noBF Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF j i _ _ h)
  | race55 j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.race55_faceB j).noBF i _ _ h)
  | ret j =>
    exact absurd hb
      ((Tile.Construction.Labels.BFNamespaceCensus.ret_faceB Tile.Construction.Family.CodebookPremisesProved.retCodebookBF j).noBF i _ _ h)
  | retSide side j =>
    exact absurd hb
      ((Tile.Construction.Labels.BFNamespaceCensus.retSide_faceB Tile.Construction.Family.CodebookPremisesProved.retCodebookBF side j).noBF
        i _ _ h)
  | seed => exact absurd hb (Tile.Construction.Labels.BFNamespaceCensus.seed_faceB.noBF i _ _ h)
  | z10b j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.z10b_faceB j).noBF i _ _ h)

end H4

section Assembly

variable {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}

end Assembly

end Tile.Construction.Orientation.CertSelNativeProved



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.CertSelNativeProved in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Select.Select in
open Tile.Construction.Family.SelectSpelling (spell nativeSpell? evenTemplates stationNames keyNames stationStateNames stationPositiveQOrder) in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Native.CommonSelectSourceDecoder (StateName) in
open Tile.Construction.Select.Fibres (StockLabel) in
open Tile.Construction.Select.CertNative (Checked X0 SelExhaustion) in
open Tile.Construction.Labels.SelExhaustion (CL tab oddD σk DigitBF) in
open Tile.Construction.Labels.BFNamespaceCensus (BFNs ForeignBF bfTails Stem Pre) in
open Tile.Construction.Native.SelectClassifier (renderSelect) in
open Tile.Construction.Select.CertSel (CertSel) in
open Tile.Construction.Passes.Fan.Route in
open Tile.Construction.Passes.Fan.StructuralRouteRoles in
open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward) in
open Tile.Construction.Passes.Fan.Core (gateTile westTile) in
set_option backward.isDefEq.respectTransparency false in
theorem solution :
    ∀ (k : Fin 4),
    ∀ t e l, Checked (tab k) t e → t e = some l →
    ¬ FBc (σk k e).opposite
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l))) :=
  @Tile.Construction.Orientation.CertSelNativeProved.H4_proof
end
