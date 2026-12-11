-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_built_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:14:33.95317+00:00
-- url     : https://prove2.me/submissions/21ceec04-a895-4a93-89e6-15bf82688e3a

import Definitions.hex_9a.hex_ad.Def_DynApproxIdx_Main_NativeFaithfulRows
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main DynApproxIdx.Main.NativeFaithfulRows
open DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.NativeReplacementTree (Row build entry prepend)

def lastEntry (xs : List OrderedNameTable.Entry) : Measure := xs.getLast?.map (fun x=>digits x.1)

theorem listSplice (old replacement : Table) (i n : ℕ) (sound : Sound orderOps old) (rep : Sound orderOps replacement) :
    Sound orderOps (splice orderOps old i n replacement) ∧
    MeasuredSequence.flatten (splice orderOps old i n replacement)=
      (MeasuredSequence.flatten old).take i++MeasuredSequence.flatten replacement++((MeasuredSequence.flatten old).drop i).drop n := by
  apply (measured_sequence_splice _ _ orderOps lastEntry (by intro x;rfl) ?_).1 _ _ _ _ sound rep
  intro xs ys
  simp only [lastEntry,List.getLast?_append,orderOps]
  cases ys.getLast? <;> rfl

theorem tipSound (e : OrderedNameTable.Entry) : Sound orderOps (some (tip orderOps e)) := by
  intro t ht;simp at ht;subst t;constructor

theorem tipFlat (e : OrderedNameTable.Entry) : flatten (some (tip orderOps e))=[e] := by
  simp [flatten,tip,Tree.contents]

theorem buildFacts (w : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) :
    Sound orderOps (build w side rs) ∧ flatten (build w side rs)=rs.map (entry w side) := by
  induction rs with
  | nil => exact ⟨by simp [build,Sound],by simp [build,flatten]⟩
  | cons r rs ih =>
    have h := listSplice (build w side rs) (some (tip orderOps (entry w side r))) 0 0 ih.1 (tipSound _)
    refine ⟨h.1,?_⟩
    change flatten (prepend (entry w side r) (build w side rs))=_
    unfold prepend;rw [h.2,tipFlat,ih.2];simp

theorem solution : NativeFaithfulRows.Spec := by
  intro op dec name w side rs
  obtain ⟨so,fl⟩:=buildFacts w side rs
  refine ⟨so,fl,fun ok e he=>?_⟩
  rw [fl] at he
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp he
  exact ok r hr
