-- Prove2me | solution 1 for Tile.Construction.Family.FNs.fupNs_owner
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:22:37.830804+00:00
-- url     : https://prove2.me/submissions/6c0ec529-7bba-4d7f-a453-f74c1b9d260b

import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Theorems.hex_1b.hex_6c.Thm_Tile_Construction_Family_OwnedFamGroupB_stitch_source_stem
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
import Theorems.hex_a4.hex_01.Thm_Tile_Construction_Family_ProbeTailOwnForeign_q6d_grammar
import Theorems.hex_f5.hex_1f.Thm_Tile_Construction_Family_OwnedFamRet_ret_grammar
import Theorems.hex_2a.hex_51.Thm_Tile_Construction_Family_OwnedFamGroupB_race55_grammar
import Theorems.hex_11.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupB_seed_grammar
import Theorems.hex_e0.hex_6b.Thm_Tile_Construction_Family_OwnedFamGroupA_originSeal_grammar
import Theorems.hex_8f.hex_d2.Thm_Tile_Construction_Family_ProbeTailOwnForeign_drp_grammar
import Theorems.hex_03.hex_1c.Thm_Tile_Construction_Family_FRoot_f_free_of
import Theorems.hex_5f.hex_44.Thm_Tile_Construction_Prefix_EvenSourceLabels_family_stem
import Theorems.hex_8c.hex_4d.Thm_Tile_Construction_Family_OwnedFamGroupA_leg_grammar
import Theorems.hex_f5.hex_9e.Thm_Tile_Construction_Family_OwnedFamGroupA_originGate_grammar
import Theorems.hex_59.hex_2d.Thm_Tile_Construction_Family_OwnedFamRet_retSide_grammar
import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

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

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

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

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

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

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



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

-- source: Tile.Construction.Labels.LabelOwnershipR1FrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1FrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Each source generator satisfies its own face-indexed emission grammar. -/
theorem emits_sound (F : Tile.Construction.Family.Family String) :
    F.FaceLabelsIn (Emits F) := by
  intro i e l h
  exact ⟨i, h⟩

/-- A source union emits on a face through one of its two summands. -/
theorem union_sound (F G : Tile.Construction.Family.Family String)
    (P Q : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun e l => P e l ∨ Q e l) := by
  intro i e l h
  cases i with
  | inl i => exact Or.inl (hF i e l h)
  | inr i => exact Or.inr (hG i e l h)

/-- The complete structural base obeys the seed/DROP/core grammar. This
follows the source union constructor, without a stock or codebook check. -/
theorem base_sound : Tile.Construction.FrameZero.Z10BStructural.base.FaceLabelsIn sourceAllows := by
  exact union_sound _ _ _ _ (emits_sound _)
    (union_sound _ _ _ _ (emits_sound _) (emits_sound _))

/-- Every installed frame obeys the transported source grammar. The proof
inverts the option map on one generator face, without inspecting stock. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).FaceLabelsIn (allows j) := by
  intro i e l h
  change (Tile.Construction.FrameZero.Z10BStructural.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  obtain ⟨a, ha, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, base_sound i _ a ha, hl⟩

end Tile.Construction.Labels.LabelOwnershipR1FrameZero



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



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

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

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

theorem Pre.lit {P ℓ : String} (h : P.toList <+: ℓ.toList) : Pre P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨String.ofList t, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem Pre.append {P ℓ : String} (h : Pre P ℓ) (x : String) : Pre P (ℓ ++ x) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ x, String.append_assoc ..⟩

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

/-- Every source FAN spelling lies in the `FAN0` or the `BF0` namespace. -/
theorem fan_spell_pre (g : Label) :
    Pre "c43-r1-FAN0" (spell g) ∨ Pre "c43-r1-BF0" (spell g) := by
  cases g with
  | north g =>
    left; cases g <;> (dsimp only [spell, northPortSpell, northBase]; try simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | guide p s g => left; cases g <;> (dsimp only [spell, guidePortSpell]; try
                                      simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | excursion p s b g => left; cases g <;> (dsimp only [spell, excursionPortSpell]; try
                                              simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | resetStart p k => left; (dsimp only [spell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | west p g => left; cases g <;> (dsimp only [spell, westPortSpell]; try simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | route p g => left; cases g <;> (dsimp only [spell, routePortSpell]; try
                                      simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | gateWire p k => left; (dsimp only [spell, gateWireSpell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | bfLaunch p => right; (dsimp only [spell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | bfReaderStart p => right; (dsimp only [spell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))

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

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem bangs_first : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]? =
    some '!' := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
      List.replicate_succ,
    List.getElem?_cons_zero]

theorem freshBase_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase a).toList[0]? = some '!' := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase]
  apply char_append
  apply char_append
  exact bangs_first

theorem freshRendered_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j).toList[0]? =
        some '!' := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
      Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact freshBase_first a
  · apply char_append
    apply char_append
    exact freshBase_first a

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Tower.StarTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Tower.StarTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

/-- **Lemma ST, inclusion form.** -/
theorem star_fibre_subset_seam (e : Direction 3) (g : String)
    (hN : ∀ u ∈ N, u e ≠ some g) :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) := by
  intro t ht
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre] at ht
  rcases Finset.mem_union.mp ht with h | h
  · exact (Finset.mem_sdiff.mp h).1
  · obtain ⟨hmem, hface⟩ := (mem_newFibre e (some g) t).mp h
    exact absurd hface (hN t hmem)

/-- Rendering keeps every character of the untagged string. -/
theorem render_char (s : String) (t : Fin 4) (n : Nat) (c : Char)
    (h : s.toList[n]? = some c) : (Tile.Construction.Family.F0DelayTagged.render
        (s, t)).toList[n]? = some c := by
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact char_append _ _ n c (char_append _ _ n c h)

theorem gateBase_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  unfold Tile.Construction.Family.F0DelayTagged.gateBase
  simp only [String.append_assoc]
  exact char_append _ _ 7 'n' (by decide)

end Tile.Construction.Tower.StarTransfer



end

-- source: Tile.Construction.Race.Labels
section

set_option autoImplicit false

namespace Tile.Construction.Race.Labels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Race.Race55Source (Role BaseLabel nativeTile)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem resetStart_chars (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' ∧
      (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[9]? =
          some 's' := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
  simp only [String.append_assoc]
  exact ⟨char_append _ _ 7 'r' (by decide), char_append _ _ 9 's' (by decide)⟩

theorem tailFork_chars (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[7]? = some 'r' ∧
      (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[9]? =
          some 's' := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
      Tile.Construction.Passes.Delay.Spelling.routePortSpell
  simp only [String.append_assoc]
  exact ⟨char_append _ _ 7 'r' (by decide), char_append _ _ 9 's' (by decide)⟩

theorem foreign_render (s : String) (t : Fin 4) (h : ForeignHead s) :
    ForeignHead (Tile.Construction.Family.F0DelayTagged.render (s, t)) := by
  have hc : ∀ n c, s.toList[n]? = some c →
      (Tile.Construction.Family.F0DelayTagged.render (s, t)).toList[n]? = some c :=
    fun n c hn => Tile.Construction.Tower.StarTransfer.render_char s t n c hn
  rcases h with h | h | h | ⟨h, h9⟩
  · exact Or.inl (hc 0 '!' h)
  · exact Or.inr (Or.inl (hc 7 'g' h))
  · exact Or.inr (Or.inr (Or.inl (hc 7 'n' h)))
  · exact Or.inr (Or.inr (Or.inr ⟨hc 7 'r' h, hc 9 's' h9⟩))

theorem final_boundary_foreign (a : Params) (j : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d, l)) :
    ForeignHead (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  obtain ⟨ph, b, f, z, hk⟩ := key_deposit a
  rw [hk] at hf
  cases z
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
          Tile.Construction.Family.FrameAction.tagAdd,
          Tile.Construction.Passes.Delay.Spelling.spell]
    exact foreign_render _ _ (Or.inr (Or.inr (Or.inr (tailFork_chars _ _ _))))
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    exact foreign_render _ _
        (Or.inr (Or.inr (Or.inl (Tile.Construction.Tower.StarTransfer.gateBase_char _ _))))

/-- **Every face label of a fresh deposit tile has a foreign head.** -/
theorem N_foreign (u : PhysicalTile 3 String) (hu : u ∈ N) (e : Direction 3) (g : String)
    (h : u e = some g) : ForeignHead g := by
  obtain ⟨a, j, i, rfl⟩ := (mem_N_iff u).mp hu
  rcases newTile_boundary_or_fresh a j i e g h with ⟨-, -, rfl⟩ | ⟨n, rfl⟩ | ⟨d, l, hf, -, rfl⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset]
    exact foreign_render _ _ (Or.inr (Or.inr (Or.inr (resetStart_chars _ _ _))))
  · exact Or.inl (freshRendered_first _ _)
  · exact final_boundary_foreign a j d l hf

/-- One kernel evaluation over the eight literal seam fork keys (48 faces). -/
theorem seamFork_foreign : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p d).toList,
      l.toList[7]? = some 'g' ∨ l.toList[7]? = some 'n' ∨
        (l.toList[7]? = some 'r' ∧ l.toList[9]? = some 's') := by
  decide +kernel

end Tile.Construction.Race.Labels



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

theorem stemGrammar_of_gen {P : List String} {F : Family String}
    (h : ∀ (i : F.Index) (e : Direction 3) (l : String), F.gen i e = some l → StemIn P l) :
    StemGrammar P F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

theorem stemGrammar_of_faceLabelsIn {P : List String} {F : Family String}
    (h : F.FaceLabelsIn (fun _ ℓ => StemIn P ℓ)) : StemGrammar P F :=
  stemGrammar_of_gen h

/-- **The disjointness table entry**: a family whose stems all separate from the heads `H` is
free of the namespace `HeadIn H`.  The separation is a decidable literal fact. -/
theorem free_of_stemGrammar {H P : List String} {F : Family String} (hG : StemGrammar P F)
    (hsep : ∀ p ∈ P, Sep p H) : Free (HeadIn H) F :=
  fun x hx d ℓ hℓ => not_headIn_of_stemIn hsep (hG x hx d ℓ hℓ)

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

/-- A frozen frame only appends its suffix. -/
theorem stemIn_frame {P : List String} {ℓ : String} (h : StemIn P ℓ) (j : Fin 4) :
    StemIn P (Tile.Construction.Frames.Frozen.label j ℓ) :=
  h.append _

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedFamGroupA
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupA

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

theorem grammar_of_gen {P : List String} {k : Fam} (h : Gen P k) :
    StemGrammar P (Inv.family k) :=
  stemGrammar_of_faceLabelsIn h

theorem gates_allows_stem (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1Gates.allows j e l) : StemIn gateStems l := by
  rcases h with hl | hl
  · exact stemIn_head (Tile.Construction.Frames.Frozen.suffix j) (by rw [hl]; rfl)
  · have hl' : l = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ Tile.Construction.Frames.Frozen.suffix
              j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact stemIn_tail (stemIn_head _ hl')

theorem bgate_gen (j : Fin 4) : Gen gateStems (.bgate j) := by
  intro i e l h
  exact gates_allows_stem j e l (Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i
      e l h)

theorem bgateSide_gen (side outer : Fin 4) : Gen gateSideStems (.bgateSide side outer) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e l h with
      ⟨_, hl⟩ | ⟨_, hl⟩
  · have hl' : l = "c43-r1-ret[D,gate]#side" ++
        (toString side.val ++ Tile.Construction.Frames.Frozen.suffix outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      exact String.append_assoc ..
    exact stemIn_head _ hl'
  · exact stemIn_tail (gates_allows_stem _ e l hl)

theorem cdprime_gen (j : Fin 4) : Gen cdprimeStems (.cdprime j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some x =>
    have hl : Tile.Construction.Frames.Frozen.label j x = l := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x
        hs
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    exact stemIn_head _ hl'

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_gen (j : Fin 4) : Gen originTagStems (.originProbeRace j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.probeRace j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_gen (j : Fin 4) : Gen originTagStems (.originRetCd j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.retCd j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

theorem bgate_grammar (j : Fin 4) : StemGrammar gateStems (Inv.family (.bgate j)) :=
  grammar_of_gen (bgate_gen j)

theorem bgateSide_grammar (s j : Fin 4) :
    StemGrammar gateSideStems (Inv.family (.bgateSide s j)) :=
  grammar_of_gen (bgateSide_gen s j)

theorem cdprime_grammar (j : Fin 4) : StemGrammar cdprimeStems (Inv.family (.cdprime j)) :=
  grammar_of_gen (cdprime_gen j)

theorem originProbeRace_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originProbeRace j)) :=
  grammar_of_gen (originProbeRace_gen j)

theorem originRetCd_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originRetCd j)) :=
  grammar_of_gen (originRetCd_gen j)

end Tile.Construction.Family.OwnedFamGroupA



end

-- source: Tile.Construction.Family.FNsFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Family.FNsFrameZero

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- A separated label is outside every namespace whose heads extend `c43-r1-F`. -/
theorem Head.not_headIn {H : List String} (hH : ∀ p ∈ H, gList <+: p.toList) {ℓ : String}
    (h : Head ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨k, hk, c, hc, hne⟩ := h
  rintro ⟨p, hp, hpre⟩
  obtain ⟨t, ht⟩ := (hH p hp).trans hpre
  apply hne
  rw [← hc, ← ht, List.getElem?_append_left (by exact hk)]

theorem Head.append {ℓ : String} (h : Head ℓ) (x : String) : Head (ℓ ++ x) := by
  obtain ⟨k, hk, c, hc, hne⟩ := h
  refine ⟨k, hk, c, ?_, hne⟩
  rw [String.toList_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

theorem head_at (ℓ : String) (k : Nat) (hk : k < 8)
    (hkn : ℓ.toList[k]? ≠ none) (hkd : ℓ.toList[k]? ≠ gList[k]?) : Head ℓ := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hkn
  exact ⟨k, hk, c, hc, fun h => hkd (by rw [hc, h])⟩

theorem faceHead_union {F G : Family String} (hF : FaceHead F) (hG : FaceHead G) :
    FaceHead (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceHead_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Head l) :
    FaceHead F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_head (l : Tile.Construction.Labels.LegSource.Label) :
    Head (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> simp only [Tile.Construction.Labels.LegSource.spell] <;> ((
                                                                                   first
                                                                                       | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_head : Head Tile.Construction.FrameZero.Seed.privateRootGlue := by
  (dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]; try simp only [])
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

/-- **Seed block.** Every face of the Z10B seed block has a separating head. -/
theorem seed_head : FaceHead Tile.Construction.FrameZero.Seed.family := by
  apply faceHead_of_stock
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Head l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_head m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_head .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_head)

section Drop

open Tile.Construction.Prefix.DropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` (separated at position 10) or
`DRP7:…` (separated at position 0). -/
theorem prefix_head (g : String) : Head (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ((
        first
            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))
  · ((
        first
            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

theorem bridge_head (g : String) (k : Nat) : Head (bridgeLabel g k) := by
  simp only [bridgeLabel]
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

theorem oldLaunch_head : Head (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

theorem portLabel_head : Head Tile.Construction.Labels.DRPString.portLabel := by
  simp only [Tile.Construction.Labels.DRPString.portLabel]
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

theorem private_prefix_head (g : String) : Head ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

/-- **Old DROP7 writer.** Read off the source fibre lemma: a face label
without a separating head would avoid every writer spelling, so its fibre
would be empty. -/
theorem old_head : FaceHead Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_head g))
    (fun g k hg => hn (hg ▸ bridge_head g k))
    (fun hg => hn (hg ▸ oldLaunch_head))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_head : FaceHead Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_head))
    (fun g hg => hn (hg ▸ private_prefix_head g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_head : FaceHead Tile.Construction.FrameZero.Drop.family :=
  faceHead_union old_head private_head

end Drop

/-- Every Q6 station spelling has a separating head. -/
theorem q6_label_head (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Head (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
                    Tile.Construction.Prefix.Spelling.northPortSpell,
                    Tile.Construction.Prefix.Spelling.northBase]; try simp only []) <;> ((
                                                                                            first
                                                                                                | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))
  | downDown l =>
    (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; try simp only [])
    ((
        first
            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
                    Tile.Construction.Prefix.Spelling.guidePortSpell]; try
                    simp only []) <;> ((
                                          first
                                              | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))
  | _ =>
    (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; try simp only [])
    ((
        first
            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

/-- Every PROBE station spelling has a separating head. -/
theorem probe_label_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.northPortSpell,
                    Tile.Construction.Prefix.ProbeReader.northBase]; try simp only []) <;> ((
                                                                                               first
                                                                                                   | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.guidePortSpell]; try
                    simp only []) <;> ((
                                          first
                                              | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))
  | _ =>
    (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]; try simp only [])
    ((
        first
            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

theorem reset_namespace_head (l : String) :
    Head (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

theorem reset_first_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
                  Tile.Construction.Prefix.WorkingReset.resetEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> ((
                                        first
                                            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

theorem reset_final_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
                  Tile.Construction.Prefix.WorkingReset.returnEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> ((
                                        first
                                            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

theorem reset_edge_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Head (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

/-- Every working-reset role face has a separating head. -/
theorem reset_role_head (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Head l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_final_head _
      | with_reducible exact reset_edge_head _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_namespace_head _

theorem return_port_head (a : Tile.Construction.Prefix.Return.Port) :
    Head (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab]; try simp only []) <;> ((
                                                                                  first
                                                                                      | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

theorem probe_reset_port_head (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Head (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_head (.north (.lo (!b) .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; try simp only []); ((
                                                                                           first
                                                                                               | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

theorem seal_port_head (a : Tile.Construction.Prefix.SealLN.Port) :
    Head (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo false .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.SealLN.spell,
          Tile.Construction.Prefix.SealLN.oddNamespace,
          Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; try simp only []); ((
                                                                                    first
                                                                                        | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 1 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 2 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 3 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 5 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 6 (by decide) <;> (simp [String.toList_append]; done))))

/-- **Core.** Every face of each of the six core components has a separating
head; the PROBE repair only appends `#side0` on `yp`. -/
theorem core_head : FaceHead Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_head m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_head r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_head m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_head m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        Head m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_head a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).append _
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_head m

/-- **`.z10b` carries no label of a namespace extending `c43-r1-F`**, every frame. -/
theorem z10b_ffree {H : List String} (hH : ∀ p ∈ H, gList <+: p.toList) (j : Fin 4) :
    (r5Inventory.family (.z10b j)).FaceLabelsIn (fun _ l => ¬ HeadIn H l) := by
  intro i e l h
  obtain ⟨a, ha, rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e l
      h
  have hz : Head a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact seed_head k _ a hk
    · exact drop_head k _ a hk
    · exact core_head k _ a hk
  exact (hz.append (Tile.Construction.Frames.Frozen.suffix j)).not_headIn hH

end Tile.Construction.Family.FNsFrameZero



end

-- source: Tile.Construction.Family.OwnedFamGroupB
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

section Seed

open Tile.Construction.Family.Seed

end Seed

section Stitch

open Tile.Construction.Prefix.Stitch

theorem q6eStitch_grammar (j : Fin 4) :
    StemGrammar stitchStems (Inv.family (.q6eStitch j)) := by
  apply stemGrammar_of_gen
  intro i e l h
  obtain ⟨x, hx, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rw [hl]
  exact stemIn_frame (stitch_source_stem _ x hx) j

end Stitch

end Tile.Construction.Family.OwnedFamGroupB



end

-- source: Tile.Construction.Family.FNs
section

set_option autoImplicit false

namespace Tile.Construction.Family.FNs

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)

open Tile.Construction.Passes.Delay.DepositRepairStock

theorem headIn_mono {H H' : List String} (hs : ∀ p ∈ H, p ∈ H') {ℓ : String}
    (h : HeadIn H ℓ) : HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hs p hp, hpre⟩

theorem hu_h2 {ℓ : String} (h : HeadIn HU ℓ) : HeadIn H2 ℓ :=
  headIn_mono (by decide) h

theorem free_of_fli {Ns : String → Prop} {F : Family String}
    (h : F.FaceLabelsIn (fun _ l => ¬ Ns l)) : Free Ns F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

theorem gateStems_sep : ∀ p ∈ gateStems, Sep p H2 := by decide

theorem gateSideStems_sep : ∀ p ∈ gateSideStems, Sep p H2 := by decide

theorem cdprimeStems_sep : ∀ p ∈ cdprimeStems, Sep p H2 := by decide

theorem legStems_sep : ∀ p ∈ legStems, Sep p H2 := by decide

theorem stitchStems_sep : ∀ p ∈ stitchStems, Sep p H2 := by decide

theorem retStems_sep : ∀ p ∈ retStems, Sep p H2 := by decide

theorem strippedStems_sep : ∀ p ∈ strippedStems, Sep p H2 := by decide

theorem seedStems_sep : ∀ p ∈ seedStems, Sep p H2 := by decide

theorem drpStems_sep : ∀ p ∈ drpStems, Sep p H2 := by decide

theorem q6dStems_sep : ∀ p ∈ q6dStems, Sep p H2 := by decide

theorem race55Stems_sep : ∀ p ∈ race55Stems, Sep p H2 := by decide

theorem originGateStems_sep : ∀ p ∈ originGateStems, Sep p H2 := by decide

theorem originTagStems_sep : ∀ p ∈ originTagStems, Sep p H2 := by decide

theorem originSealStems_sep : ∀ p ∈ originSealStems, Sep p H2 := by decide

/-- The six coarse F roots separate from both namespaces. -/
theorem fRoots_sep : ∀ p ∈ Tile.Construction.Family.FRoot.fRoots, Sep p H2 := by decide

/-- The literal stems of the structural Q6E source separate from both namespaces. -/
theorem q6eStems_sep : ∀ p ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
    Sep (String.ofList p) H2 := by decide

theorem h2_heads : ∀ p ∈ H2, Tile.Construction.Family.FNsFrameZero.gList <+: p.toList := by decide

/-- **The eighteen other catalogue families carry no `H2` label**, every frame and side. -/
theorem foreign_free (k : Fam) (hk : ¬ Owner k) : Free (HeadIn H2) (Inv.family k) := by
  cases k with
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) gateStems_sep
  | bgateSide s j => exact free_of_stemGrammar (bgateSide_grammar s j) gateSideStems_sep
  | cbp s => exact (hk trivial).elim
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) cdprimeStems_sep
  | drp j => exact free_of_stemGrammar (drp_grammar j) drpStems_sep
  | f j => exact Tile.Construction.Family.FRoot.f_free_of fRoots_sep j
  | fan s => exact (hk trivial).elim
  | fup s => exact (hk trivial).elim
  | leg j => exact free_of_stemGrammar (leg_grammar j) legStems_sep
  | originGate j => exact free_of_stemGrammar (originGate_grammar j) originGateStems_sep
  | originProbeRace j =>
    exact free_of_stemGrammar (originProbeRace_grammar j) originTagStems_sep
  | originRetCd j => exact free_of_stemGrammar (originRetCd_grammar j) originTagStems_sep
  | originSeal j => exact free_of_stemGrammar (originSeal_grammar j) originSealStems_sep
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) q6dStems_sep
  | q6eStitch j => exact free_of_stemGrammar (q6eStitch_grammar j) stitchStems_sep
  | q6e j =>
    apply free_of_fli
    intro i e l h
    change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e = some l at h
    obtain ⟨p, hp, rest, rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e l h
    exact not_headIn_of_sep (q6eStems_sep p hp)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) race55Stems_sep
  | ret j => exact free_of_stemGrammar (ret_grammar j) retStems_sep
  | retSide s j => exact free_of_stemGrammar (retSide_grammar s j) strippedStems_sep
  | seed => exact free_of_stemGrammar seed_grammar seedStems_sep
  | z10b j =>
    intro x hx d ℓ hℓ
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
    exact Tile.Construction.Family.FNsFrameZero.z10b_ffree h2_heads j i d ℓ hℓ

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Seed.RootedNative (fan_spell_pre replace_hit replace_keep)

/-- The proof of `Tile.Construction.Family.GateFibre.fan_labelName_sep`, keeping `AN` in the first
branch. -/
theorem fan_labelName_fine (side : Fin 4) (g : Label) :
    (∃ rest, Tile.Construction.Passes.Fan.String.labelName side g = "c43-r1-FAN" ++ rest) ∨
      (∃ rest, Tile.Construction.Passes.Fan.String.labelName side g = "c43-r1-B" ++ rest) := by
  unfold Tile.Construction.Passes.Fan.String.labelName Tile.Construction.Passes.Fan.String.sideSpell
  rcases fan_spell_pre g with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h0 : spell g = "c43-r1-" ++ ("FAN0" ++ r) := by
      rw [hr, ← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("FAN" ++ toString side.val ++ t1) =
        "c43-r1-FAN" ++ (toString side.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-FAN" (toString side.val ++ t1) "BF0"
      ("BF" ++ toString side.val) (by decide) (by decide)
    rw [h2]
    exact Or.inl ⟨_, rfl⟩
  · rw [hr]
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-BF0" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-BF0" ++ t1 = "c43-r1-" ++ ("BF0" ++ t1) := by
      rw [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" t1 "BF0" ("BF" ++ toString side.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("BF" ++ toString side.val ++ t2) =
        "c43-r1-B" ++ ("F" ++ toString side.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact Or.inr ⟨_, rfl⟩

theorem fan_fine_gen (side : Fin 4) : Gen fanFine (.fan side) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame side)
    ((Tile.Construction.Passes.Fan.String.sourceFamily side).gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨x, hx, hl⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Passes.Fan.String.ownFamily.gen i _).map
      (Tile.Construction.Passes.Fan.String.labelName side) = some x at hx
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hx
  subst hl hg
  rcases fan_labelName_fine side g with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · exact stemIn_head (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fan.String.outerFrame side))
      (by rw [Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc])
  · exact stemIn_tail (stemIn_head (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fan.String.outerFrame side))
      (by rw [Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]))

theorem fan_fine_grammar (s : Fin 4) : StemGrammar fanFine (Inv.family (.fan s)) :=
  grammar_of_gen (fan_fine_gen s)

theorem fanFine_sep : ∀ p ∈ fanFine, Sep p HU := by decide

/-- **FAN carries no FUP-namespace label.** -/
theorem fan_free_HU (s : Fin 4) : Free (HeadIn HU) (Inv.family (.fan s)) :=
  free_of_stemGrammar (fan_fine_grammar s) fanFine_sep

end Fan

section Cbp

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative

end Cbp

section Star

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

/-- An `H2` label has `c` first and `F` at position 7. -/
theorem h2_chars {l : String} (h : HeadIn H2 l) :
    l.toList[0]? = some 'c' ∧ l.toList[7]? = some 'F' := by
  obtain ⟨p, hp, hpre⟩ := h
  obtain ⟨t, ht⟩ := (h2_heads p hp).trans hpre
  rw [← ht]
  exact ⟨rfl, rfl⟩

/-- An `H2` label is not a fresh-deposit or seam-fork label. -/
theorem not_foreignHead {l : String} (h : HeadIn H2 l) : ¬ Tile.Construction.Race.Labels.ForeignHead
    l := by
  obtain ⟨h0, h7⟩ := h2_chars h
  rintro (h' | h' | h' | ⟨h', -⟩)
  · rw [h0] at h'; exact absurd (Option.some.inj h') (by decide)
  · rw [h7] at h'; exact absurd (Option.some.inj h') (by decide)
  · rw [h7] at h'; exact absurd (Option.some.inj h') (by decide)
  · rw [h7] at h'; exact absurd (Option.some.inj h') (by decide)

/-- **A U\* tile presenting an `H2` label is a U0 tile.** -/
theorem star_mem_U0 (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : HeadIn H2 L) :
    B ∈ r5Inventory.stock := by
  have hseam := Tile.Construction.Tower.StarTransfer.star_fibre_subset_seam e L
    (fun u hu he => not_foreignHead hL (Tile.Construction.Race.Labels.N_foreign u hu e L he))
    (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hB, hBe⟩)
  obtain ⟨hs, hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp hseam
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff B).mp hs with
      ⟨h0, -⟩ | ⟨j, p, -, rfl⟩
  · exact h0
  · exfalso
    have hl := Tile.Construction.Race.Labels.seamFork_foreign j p e L (by rw [hface]; simp)
    obtain ⟨-, h7⟩ := h2_chars hL
    rcases hl with h | h | ⟨h, -⟩ <;> rw [h7] at h <;> exact absurd (Option.some.inj h) (by decide)

end Star

attribute [local irreducible] E N starInventory Tile.Construction.Family.Inventory.stock

/-- A U\* tile presenting an `H2` label is a FUP, FAN or CBP tile. -/
theorem h2_owner (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : HeadIn H2 L) :
    ∃ k, Owner k ∧ B ∈ (Inv.family k).stock := by
  obtain ⟨k, i, rfl⟩ := Tile.Construction.Family.Inventory.mem_stock_iff_gen.mp
      (star_mem_U0 _ hB e L hBe hL)
  have hk := Tile.Construction.Family.Family.gen_mem_stock _ i
  by_cases ho : Owner k
  · exact ⟨k, ho, hk⟩
  · exact (foreign_free k ho _ hk e L hBe hL).elim

/-- **Every U\* tile presenting a FUP-namespace label, on any face, is a FUP or a CBP tile.** -/
theorem fupNs_owner_proof (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : HeadIn HU L) :
    (∃ s, B ∈ (Inv.family (.fup s)).stock) ∨ (∃ s, B ∈ (Inv.family (.cbp s)).stock) := by
  obtain ⟨k, ho, hk⟩ := h2_owner B hB e L hBe (hu_h2 hL)
  cases k with
  | fup s => exact Or.inl ⟨s, hk⟩
  | cbp s => exact Or.inr ⟨s, hk⟩
  | fan s => exact (fan_free_HU s B hk e L hBe hL).elim
  | _ => exact ho.elim

end Tile.Construction.Family.FNs



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.FNs in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamGroupA in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.OwnedFamCbp in
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems) in
open Tile.Construction.Passes.Delay.DepositRepairStock in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.Spelling in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Seed.RootedNative in
theorem solution :
    ∀ (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : HeadIn HU L),
    (∃ s, B ∈ (Inv.family (.fup s)).stock) ∨ (∃ s, B ∈ (Inv.family (.cbp s)).stock) :=
  @Tile.Construction.Family.FNs.fupNs_owner_proof
end
