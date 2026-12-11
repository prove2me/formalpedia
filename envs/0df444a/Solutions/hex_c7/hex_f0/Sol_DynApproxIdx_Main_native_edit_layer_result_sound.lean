-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_result_sound
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T15:37:59.933818+00:00
-- url     : https://prove2.me/submissions/96ca7edd-d3b1-415f-a5f2-eab8b02abce8

import Definitions.hex_45.hex_b0.Def_DynApproxIdx_Main_NativeEditLayerResultSound
import Theorems.hex_d2.hex_a7.Thm_DynApproxIdx_Main_native_faithful_built_rows
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeEditLayerResultSound
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeReplacementTree (build)
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.MeasuredSequence (Sound splice)

private def lastEntry (xs : List OrderedNameTable.Entry) : Measure :=
  xs.getLast?.map (fun x => digits x.1)

private theorem spliceSound (old replacement : Table) (i n : ℕ)
    (hOld : Sound orderOps old) (hReplacement : Sound orderOps replacement) :
    Sound orderOps (splice orderOps old i n replacement) := by
  have joins : ∀ xs ys, lastEntry (xs ++ ys) = orderOps.combine (lastEntry xs) (lastEntry ys) := by
    intro xs ys
    simp only [lastEntry, List.getLast?_append, orderOps]
    cases ys.getLast? <;> rfl
  exact ((measured_sequence_splice Entry Measure orderOps lastEntry (by intro x; rfl) joins).1
    old replacement i n hOld hReplacement).1

theorem solution : NativeEditLayerResultSound.Spec := by
  intro p hOriginal
  have hRows := native_faithful_built_rows p.op p.decode p.name p.current.widths p.current.sides p.current.rows
  exact spliceSound p.current.original (build p.current.widths p.current.sides p.current.rows)
    p.current.cut p.current.remove hOriginal hRows.1
