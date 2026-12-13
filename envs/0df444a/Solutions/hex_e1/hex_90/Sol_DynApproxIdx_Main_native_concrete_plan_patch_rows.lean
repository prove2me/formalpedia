-- Prove2me | solution 1 for DynApproxIdx.Main.native_concrete_plan_patch_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T02:27:53.159367+00:00
-- url     : https://prove2.me/submissions/b60df5c2-324e-44ae-bb92-bb29b29fe611

import Definitions.hex_bc.hex_a8.Def_DynApproxIdx_Main_NativeConcretePlanPatchRows
import Theorems.hex_d5.hex_e1.Thm_DynApproxIdx_Main_native_concrete_replacement_rows

open DynApproxIdx.Main
open NativeConcretePlanPatchRows NativeConcreteReplacementRows NativeExecuteEditLayer
open NativeExecutePatchPair NativeReplacementTree NumericParsePass

theorem solution : NativeConcretePlanPatchRows.Spec := by
  intro p
  have ho := native_concrete_replacement_rows p.dictionary
    (p.left.rows p.edges p.current.sides)
  have hn := native_concrete_replacement_rows p.middleTable
    (p.right.rows p.edges p.current.sides)
  simpa [NativeConcretePlanPatchRows.oldRows, NativeConcretePlanPatchRows.newRows,
    NativeExecuteEditLayer.Plan.middleTable] using ⟨ho.1, ho.2.1, ho.2.2, hn.1, hn.2.1, hn.2.2⟩

