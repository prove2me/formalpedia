-- Prove2me | solution 1 for DynApproxIdx.Main.native_prune_empty_errata_catalog_tasks
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:37:00.78499+00:00
-- url     : https://prove2.me/submissions/0ee773b8-c740-477e-b16e-3b8ee8d72f32

import Definitions.hex_0a.hex_d0.Def_DynApproxIdx_Main_NativeErrataPruneCatalogTasks
import Theorems.hex_18.hex_ad.Thm_DynApproxIdx_Main_native_expand_errata_catalog_tasks

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPruneCatalogTasks
open DynApproxIdx.Main.NativeErrataCatalogTasks (Task contents advance rank familyFor)
open DynApproxIdx.Main.ErrataBuckets (Entry)

private theorem emptyFamily (edit : Bool) : familyFor edit []=⟨[[]],[[],[]],[]⟩ := by
  cases edit <;> simp [familyFor,StaticCatalogs.family,SubstitutionCoordinates.familyH,StaticCatalogs.depthCatalogs,
    StaticCatalogs.groups,StaticCatalogs.depthSuffixes,StaticCatalogs.hierarchy,StaticCatalogs.handles,
    ErrataBuckets.bins,ErrataBuckets.gather,ErrataBuckets.weights,ErrataBuckets.grouped,BatchedErrata.payloads,
    BatchedErrata.transform,GroupRouting.members,WeightedGroups.contents,WeightedGroups.build,WeightedGroups.split]

private theorem emptyStep (edit : Bool) (t : Task) (empty : data t=[]) :
    ((advance edit t).1.filter keep)=[] ∧ ∀ x∈(advance edit t).2,data x=[] := by
  cases t with
  | root k m db =>
    change db=[] at empty
    subst db
    cases k <;> simp [advance,keep,data]
  | layer k low m db =>
    change db=[] at empty
    subst db
    cases m <;> simp [advance,emptyFamily,keep,data]

private theorem emptyContents (edit : Bool) (t : Task) (empty : data t=[]) : catalogs edit t = [] := by
  have wf : WellFounded (fun a b : Task=>Prod.Lex (·<·) (·<·) (rank a) (rank b)) :=
    InvImage.wf rank ((Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  induction t using wf.induction with
  | h t ih =>
    obtain ⟨step,smaller⟩:=native_expand_errata_catalog_tasks edit t
    obtain ⟨emit,sub⟩:=emptyStep edit t empty
    unfold catalogs
    rw [step,List.filter_append,emit,List.nil_append]
    rw [List.filter_flatMap]
    have clear : ∀ x∈(advance edit t).2,(contents edit x).filter keep=[] :=
      fun x member=>ih x (smaller x member) (sub x member)
    exact List.flatMap_eq_nil_iff.mpr clear

private theorem activeOrEmpty (t : Task) : active t=true ∨ data t=[] := by
  unfold active keep
  cases h : data t <;> simp

private theorem dropEmpty (edit : Bool) (xs : List Task) :
    (xs.filter active).flatMap (catalogs edit)=xs.flatMap (catalogs edit) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases activeOrEmpty x with keepRow | dropRow
    · simp [keepRow,ih]
    · have off : active x=false := by simp [active,keep,dropRow]
      simp [off,emptyContents edit x dropRow,ih]

theorem solution : NativeErrataPruneCatalogTasks.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro edit t next
    obtain ⟨step,smaller⟩:=native_expand_errata_catalog_tasks edit t
    rcases activeOrEmpty t with live | empty
    · have use : next=((advance edit t).1.filter keep,(advance edit t).2.filter active) := by simp [next,prune,live]
      rw [use]
      refine ⟨?_,?_⟩
      · rw [dropEmpty]
        unfold catalogs
        rw [step,List.filter_append,List.filter_flatMap]
      · intro x member
        obtain ⟨inList,enabled⟩:=List.mem_filter.mp member
        exact ⟨enabled,smaller x inList⟩
    · have no : active t=false := by simp [active,keep,empty]
      exact ⟨by simpa [next,prune,no] using emptyContents edit t empty,
        fun x mem=>by simp [next,prune,no] at mem⟩
  · intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x <;> simp [keep,ih]
  · intro db xs nonempty
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | nil => simp [keep,IndexedErrata.offset,nonempty,ih]
      | cons a rest => simp [keep,IndexedErrata.offset,ih]
