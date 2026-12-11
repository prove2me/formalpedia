-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_no_letter
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T21:47:31.727965+00:00
-- url     : https://prove2.me/submissions/feb1b650-ac11-4e8a-8017-2046a6ce71ba

import Definitions.hex_4b.hex_a8.Def_DynApproxIdx_Main_NativeEditLayerNoLetter
import Theorems.hex_d2.hex_a7.Thm_DynApproxIdx_Main_native_faithful_built_rows
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeEditLayerNoLetter
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeReplacementTree (build entry)
open DynApproxIdx.Main.NativeCompanionReplay (labelAllowed)
open DynApproxIdx.Main.OrderedNameTable (orderOps)
open DynApproxIdx.Main.MeasuredSequence (Sound splice flatten)

private def lastEntry (xs : List OrderedNameTable.Entry) : OrderedNameTable.Measure :=
  xs.getLast?.map (fun x => OrderedNameTable.digits x.1)

private theorem flattenSplice (old replacement : OrderedNameTable.Table) (i n : ℕ)
    (hOld : Sound orderOps old) (hReplacement : Sound orderOps replacement) :
    flatten (splice orderOps old i n replacement) =
      (flatten old).take i ++ flatten replacement ++ ((flatten old).drop i).drop n := by
  have joins : ∀ xs ys, lastEntry (xs ++ ys) = orderOps.combine (lastEntry xs) (lastEntry ys) := by
    intro xs ys
    simp only [lastEntry, List.getLast?_append, orderOps]
    cases ys.getLast? <;> rfl
  have h := (measured_sequence_splice OrderedNameTable.Entry OrderedNameTable.Measure
    orderOps lastEntry (by intro x; rfl) joins).1 old replacement i n hOld hReplacement
  exact h.2

theorem solution : NativeEditLayerNoLetter.Spec := by
  intro p hSound hOld e he
  have hbuild := native_faithful_built_rows p.op p.decode p.name p.current.widths p.current.sides p.current.rows
  have hBuildAllowed : NoLetter (build p.current.widths p.current.sides p.current.rows) := by
    intro z hz
    rw [hbuild.2.1] at hz
    rcases List.mem_map.mp hz with ⟨r, hr, hEq⟩
    subst z
    change labelAllowed (if p.current.sides r.2 then OrderedNameTable.Key.pair
      (NativeReplacementTree.arity r) (NativeReplacementTree.unitWidth p.current.widths r)
      else OrderedNameTable.Key.power (NativeReplacementTree.arity r)
        (NativeReplacementTree.unitWidth p.current.widths r))
    cases p.current.sides r.2 <;> simp [NativeCompanionReplay.labelAllowed]
  have hFlat := flattenSplice p.current.original
    (build p.current.widths p.current.sides p.current.rows) p.current.cut p.current.remove hSound hbuild.1
  change e ∈ flatten (splice orderOps p.current.original p.current.cut p.current.remove
    (build p.current.widths p.current.sides p.current.rows)) at he
  rw [hFlat] at he
  simp only [List.mem_append] at he
  rcases he with he | hSuffix
  · rcases he with hTake | hBuild
    · exact hOld e (List.mem_of_mem_take hTake)
    · exact hBuildAllowed e hBuild
  · exact hOld e (List.mem_of_mem_drop (List.mem_of_mem_drop hSuffix))
