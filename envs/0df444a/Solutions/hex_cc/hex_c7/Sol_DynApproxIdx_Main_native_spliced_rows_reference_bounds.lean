-- Prove2me | solution 1 for DynApproxIdx.Main.native_spliced_rows_reference_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T14:01:08.592162+00:00
-- url     : https://prove2.me/submissions/e92b6668-54e9-4205-9e56-941e68c6424b

import Definitions.hex_5a.hex_5c.Def_DynApproxIdx_Main_NativeSplicedRowsReferenceBounds
import Theorems.hex_d2.hex_a7.Thm_DynApproxIdx_Main_native_faithful_built_rows
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main.NativeSplicedRowsReferenceBounds
open DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.NativeFaithfulRows

private def lastEntry (xs : List DynApproxIdx.Main.OrderedNameTable.Entry) :
    DynApproxIdx.Main.OrderedNameTable.Measure :=
  xs.getLast?.map (fun x => DynApproxIdx.Main.OrderedNameTable.digits x.1)

private theorem flattenSplice (old replacement : DynApproxIdx.Main.OrderedNameTable.Table)
    (i n : ℕ) (sold : Sound orderOps old) (srep : Sound orderOps replacement) :
    flatten (splice orderOps old i n replacement) =
      (flatten old).take i ++ flatten replacement ++ ((flatten old).drop i).drop n := by
  have h := DynApproxIdx.Main.measured_sequence_splice DynApproxIdx.Main.OrderedNameTable.Entry
    DynApproxIdx.Main.OrderedNameTable.Measure orderOps lastEntry (by intro x; rfl) (by
      intro xs ys
      simp only [lastEntry, List.getLast?_append, orderOps]
      cases ys.getLast? <;> rfl)
  exact (h.1 old replacement i n sold srep).2

theorem solution : DynApproxIdx.Main.NativeSplicedRowsReferenceBounds.Spec := by
  intro old i n width side rows L L' sold oldBound hprefix rowsBound e he
  have hbuild := DynApproxIdx.Main.native_faithful_built_rows DynApproxIdx.Main.FragmentPass.runs
    (fun _ => DynApproxIdx.Main.ParseSymbol.letter 0) (fun _ => 0) width side rows
  have hsplice := flattenSplice old (build width side rows) i n sold hbuild.1
  have hlen := hprefix.length_le
  rw [hsplice] at he
  rcases List.mem_append.mp he with hleft | htail
  · rcases List.mem_append.mp hleft with ht | hr
    · exact Nat.lt_of_lt_of_le (oldBound e (List.mem_of_mem_take ht)) hlen
    · rw [hbuild.2.1] at hr
      rcases List.mem_map.mp hr with ⟨r, hrrow, heq⟩
      rw [← heq]
      simpa [DynApproxIdx.Main.NativeReplacementTree.entry] using rowsBound r hrrow
  · exact Nat.lt_of_lt_of_le
      (oldBound e (List.mem_of_mem_drop (List.mem_of_mem_drop htail))) hlen
